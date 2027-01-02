import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Besluitvorming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Administratie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Toegangsvorm
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Burgerlijk Wetboek Boek 2: notariële akte, leden en bestuur van de vereniging

Bron: BWBR0003045, toestand 1 januari 2027.
<https://wetten.overheid.nl/BWBR0003045/2027-01-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:27 lid 2–5 en 2:28: de vereniging zonder akte kan bij besluit van de
algemene vergadering alsnog akte en statuten laten passeren. Nederlands mag,
Fries alleen bij zetel in Fryslân. De volmacht moet schriftelijk zijn.
De notaris is aansprakelijk voor door zijn verzuim veroorzaakte schade. -/
@[artikel "2:27" 2, artikel "2:27" 5, artikel "2:28" 1, artikel "2:28" 2]
def art2_28_statutenInAkte (later statutenAlInAkte vergaderingBesloot nederlands fries zetelFryslân : Bool)
    (volmachtNodig volmachtSchriftelijk : Bool) (statuten : Statuten) (schadeDoorVerzuimNotaris : Nat) :
    Bool × Nat :=
  let voldoet := (nederlands || (fries && zetelFryslân)) && (!volmachtNodig || volmachtSchriftelijk) &&
    art2_27_lid4_volledig statuten
  let bevoegd := !later || (!statutenAlInAkte && vergaderingBesloot)
  (bevoegd && voldoet, if voldoet then 0 else schadeDoorVerzuimNotaris)

/-- Art. 2:29: de vereniging met akte moet bij het handelsregister worden
ingeschreven en een authentiek afschrift of uittreksel met de statuten neerleggen.
De handelend bestuurder is voor het geheel medeaansprakelijk zolang een van
beide opgaven ontbreekt. -/
@[artikel "2:29" 1, artikel "2:29" 2]
def art2_29_aansprakelijk (statutenInAkte eersteInschrijvingOpgegeven authentiekStukNeergelegd
    bestuurderBondVereniging : Bool) : Bool :=
  statutenInAkte && bestuurderBondVereniging && !(eersteInschrijvingOpgegeven && authentiekStukNeergelegd)

/-- Art. 2:30 lid 1: beperkte rechtsbevoegdheid sluit verkrijging van een
registergoed en optreden als erfgenaam uit. -/
@[artikel "2:30" 1]
def art2_30_magVerkrijgen (statutenInAkte alsErfgenaam : Bool) (goed : Goed) : Bool :=
  statutenInAkte || (!alsErfgenaam && !goed.registergoed)

/-- Art. 2:30 lid 2–4: bij een vereniging zonder akte gaan, voor "schulden uit een rechtshandeling", de bestuurders ten tijde
van opeisbaarheid voor, gevolgd door de bestuurders ten tijde van de handeling.
Wie nooit is geraadpleegd en voor eigen verantwoordelijkheid weigerde, is uitgesloten.
Als niemand resteert zijn de handelenden aansprakelijk. Bij inschrijving moet
de wederpartij aannemelijk maken welk bedrag de vereniging niet zal voldoen. -/
@[artikel "2:30" 2, artikel "2:30" 3, artikel "2:30" 4]
def art2_30_verbondenen (uitRechtshandeling inschrijving : Bool) (bestuurBijOpeisbaar bestuurBijHandeling
    nietGeraadpleegdEnGeweigerd handelenden : List Nat) (schuld aannemelijkOnbetaald : Nat) : List Nat × Nat :=
  let uitgezonderd := fun n => !nietGeraadpleegdEnGeweigerd.contains n
  let eerst := bestuurBijOpeisbaar.filter uitgezonderd
  let daarna := bestuurBijHandeling.filter uitgezonderd
  let wie := if !eerst.isEmpty then eerst else if !daarna.isEmpty then daarna else handelenden
  if uitRechtshandeling then (wie, if inschrijving then min schuld aannemelijkOnbetaald else schuld) else ([], 0)

/-- De informele vereniging kan geen grond verkrijgen. Inschrijving zonder
notariële akte beperkt het bedrag waarvoor de bestuurders instaan tot wat
aannemelijk onbetaald blijft. Bij een akte volstaat de inschrijving alleen niet.
Voor een schuld die niet uit een rechtshandeling komt, zoals een ongeluk, zijn zij hier niet verbonden. -/
theorem art2_29_en_30_inschrijving :
    art2_29_aansprakelijk true true false true = true ∧
    art2_29_aansprakelijk true true true true = false ∧
    art2_30_magVerkrijgen false false voorbeeldGrond = false ∧
    art2_30_magVerkrijgen false false voorbeeldFiets = true ∧
    art2_30_magVerkrijgen false true voorbeeldFiets = false ∧
    art2_30_verbondenen true true [1, 2] [3] [1] [4] 100 40 = ([2], 40) ∧
    art2_30_verbondenen true false [1] [3] [1, 3] [4] 100 40 = ([4], 100) ∧
    art2_30_verbondenen false false [1] [3] [] [4] 100 40 = ([], 0) := by decide

/-- Art. 2:33: behoudens afwijkende statuten laat het bestuur toe, met de
mogelijkheid van toelating alsnog door de algemene vergadering. -/
@[artikel "2:33"]
def art2_33_toelating (bestuurLaatToe vergaderingLaatAlsnogToe : Bool) (statutaireUitkomst : Option Bool) : Bool :=
  statutaireUitkomst.getD (bestuurLaatToe || vergaderingLaatAlsnogToe)

/-- Waardoor een ander het lidmaatschap zou krijgen. -/
@[artikel "2:34" 1, artikel "2:34" 2]
inductive Lidmaatschapsovergang where
  /-- Het lid draagt het over, zoals bij verkoop. -/
  | overdracht
  /-- Fusie of splitsing van een lid dat een rechtspersoon is. `houdtOpTeBestaan`: na een afsplitsing bestaat het lid nog. -/
  | fusieOfSplitsing (houdtOpTeBestaan : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:34: het lidmaatschap is persoonlijk en gaat dus niet over, behalve van een rechtspersoon die door fusie of splitsing
"ophoudt te bestaan" op de verkrijger (bij splitsing: die uit de beschrijving). De statuten kunnen anders bepalen. -/
@[artikel "2:34" 1, artikel "2:34" 2]
def art2_34_overgang (o : Lidmaatschapsovergang) (verkrijger : Nat)
    (statutaireUitkomst : Option (Option Nat)) : Option Nat :=
  statutaireUitkomst.getD (if o = .fusieOfSplitsing true then some verkrijger else none)

/-- Een orgaan van de vereniging, of een ander die de statuten aanwijzen. -/
@[artikel "2:35" 2, artikel "2:35" 4, artikel "2:44" 6, artikel "2:47" 7]
inductive OrgaanVereniging where
  | bestuur | raadVanCommissarissen | algemeneVergadering | statutairAangewezen
  deriving DecidableEq, Repr

/-- De twee manieren waarop de vereniging het lidmaatschap beëindigt (art. 2:35 lid 1 onder c en d). -/
@[artikel "2:35" 1]
inductive BeeindigingDoorVereniging where
  | opzegging | ontzetting
  deriving DecidableEq, Repr

/-- Art. 2:35 lid 2 en 3: waarom de vereniging het lidmaatschap beëindigt. -/
@[artikel "2:35" 2, artikel "2:35" 3]
inductive Lidmaatschapsgrond where
  /-- "in de gevallen in de statuten genoemd" -/
  | statutaireGrond
  /-- Het lid voldoet niet meer aan de statutaire vereisten. -/
  | voldoetNietMeer
  /-- Voortduren kan redelijkerwijs niet van de vereniging worden gevergd. -/
  | voortzettingOnredelijk
  /-- "in strijd met de statuten, reglementen of besluiten der vereniging" -/
  | normGeschonden
  /-- Het lid benadeelt de vereniging "op onredelijke wijze". -/
  | onredelijkBenadeeld
  deriving DecidableEq, Repr

/-- Art. 2:35 lid 2 en 3: de eerste drie gronden dragen een opzegging, de laatste twee een ontzetting. -/
@[artikel "2:35" 2, artikel "2:35" 3]
def Lidmaatschapsgrond.draagt : Lidmaatschapsgrond → BeeindigingDoorVereniging → Bool
  | .normGeschonden, b | .onredelijkBenadeeld, b => b == .ontzetting
  | _, b => b == .opzegging

/-- Een besluit van de vereniging om iemands lidmaatschap te beëindigen. -/
@[artikel "2:35" 2, artikel "2:35" 4]
structure Lidmaatschapsdaad where
  soort : BeeindigingDoorVereniging
  gronden : List Lidmaatschapsgrond
  door : OrgaanVereniging := .bestuur
  /-- Het andere orgaan waaraan de statuten juist deze soort beëindiging opdragen. -/
  opgedragenAan : Option OrgaanVereniging := none
  /-- Het beroep tegen de ontzetting is gegrond verklaard. -/
  beroepGegrond : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:35 lid 2–4: het besluit is genomen door het bestuur, of door het orgaan dat de statuten daarvoor aanwijzen, heeft een grond en
is niet in beroep vernietigd. -/
@[artikel "2:35" 2, artikel "2:35" 3, artikel "2:35" 4]
def Lidmaatschapsdaad.beeindigt (l : Lidmaatschapsdaad) : Bool :=
  l.door == l.opgedragenAan.getD .bestuur && l.gronden.any (·.draagt l.soort) && !l.beroepGegrond

/-- Art. 2:35 lid 4: tegen dit besluit staat beroep open: een ontzetting, "behalve wanneer krachtens de statuten het besluit door de
algemene vergadering is genomen". -/
@[artikel "2:35" 4]
def Lidmaatschapsdaad.beroepOpen (l : Lidmaatschapsdaad) : Bool :=
  l.soort == .ontzetting && !(l.door == .algemeneVergadering && l.opgedragenAan == some .algemeneVergadering)

/-- Art. 2:35 lid 1: het lidmaatschap eindigt door overlijden, tenzij de statuten overgang krachtens erfrecht toelaten, door opzegging
door het lid, of door een opzegging of ontzetting door de vereniging. Het tijdstip van een opzegging volgt uit art. 2:36, dat van een ontzetting
uit `art2_35_ontzettingDefinitief`. -/
@[artikel "2:35" 1]
def art2_35_eindigt (overleden vererftVolgensStatuten lidZegtOp : Bool) (daad : Option Lidmaatschapsdaad) : Bool :=
  (overleden && !vererftVolgensStatuten) || lidZegtOp || daad.any (·.beeindigt)

/-- De kennisgeving van een ontzetting aan het lid. -/
@[artikel "2:35" 4]
structure Ontzettingsbericht where
  ontvangen : Dag
  schriftelijk : Bool := true
  /-- "met opgave van redenen" -/
  metRedenen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:35 lid 4: de laatste dag om in beroep te gaan. De termijn begint "na ontvangst" van een schriftelijk en gemotiveerd bericht en
duurt een maand, die de Algemene termijnenwet zo nodig verlengt, of langer volgens de statuten; zo'n statutaire termijn is geen termijn
"in een wet" en wordt niet verlengd. `none`: zij loopt nog niet, of beroep staat niet open. -/
@[artikel "2:35" 4]
def art2_35_laatsteBeroepsdag (daad : Lidmaatschapsdaad) (bericht : Option Ontzettingsbericht)
    (maandenVolgensStatuten : Nat) : Option Dag :=
  if daad.beroepOpen then
    (bericht.filter fun b => b.schriftelijk && b.metRedenen).bind fun b =>
      if maandenVolgensStatuten ≤ 1 then AlgemeneTermijnenwet.einddag b.ontvangen (.maanden 1)
      else some (Kalender.maandenLater b.ontvangen maandenVolgensStatuten)
  else none

/-- Art. 2:35 lid 4: het beroep is op tijd ingesteld. De maand is alleen een uiterste grens: ook voordat zij loopt, dus vóór ontvangst van
het bericht of na een bericht zonder redenen of niet op schrift, kan het lid in beroep. -/
@[artikel "2:35" 4]
def art2_35_beroepOpTijd (daad : Lidmaatschapsdaad) (bericht : Option Ontzettingsbericht)
    (maandenVolgensStatuten : Nat) (ingesteld : Option Dag) : Bool :=
  daad.beroepOpen && ingesteld.any fun i =>
    (art2_35_laatsteBeroepsdag daad bericht maandenVolgensStatuten).all (i ≤ ·)

/-- Art. 2:35 lid 4: het lid is op dag `d` geschorst: "Gedurende de beroepstermijn en hangende het beroep". Leeskeuze: de schorsing eindigt
met de beslissing op het beroep (`beslist`), ook als de termijn dan nog loopt. Letterlijk duurt zij tot het einde van de termijn. -/
@[artikel "2:35" 4]
def art2_35_geschorst (daad : Lidmaatschapsdaad) (bericht : Option Ontzettingsbericht)
    (maandenVolgensStatuten : Nat) (ingesteld beslist : Option Dag) (d : Dag) : Bool :=
  let opTijd := art2_35_beroepOpTijd daad bericht maandenVolgensStatuten ingesteld
  let termijnLoopt := bericht.any (·.ontvangen ≤ d) &&
    (art2_35_laatsteBeroepsdag daad bericht maandenVolgensStatuten).any (d ≤ ·)
  !(opTijd && beslist.any (· ≤ d)) && (termijnLoopt || (opTijd && ingesteld.any (· ≤ d)))

/-- Art. 2:35 lid 1 onder d en lid 4: op dag `d` is het lidmaatschap door de ontzetting geëindigd. Tot dan is het lid alleen geschorst: het
eindigt als de termijn zonder beroep voorbij is, of als het beroep niet gegrond is verklaard. Staat geen beroep open, dan eindigt het met
het besluit (`besloten`). -/
@[artikel "2:35" 1, artikel "2:35" 4]
def art2_35_ontzettingDefinitief (daad : Lidmaatschapsdaad) (besloten : Dag) (bericht : Option Ontzettingsbericht)
    (maandenVolgensStatuten : Nat) (ingesteld beslist : Option Dag) (d : Dag) : Bool :=
  daad.soort == .ontzetting && daad.beeindigt && decide (besloten ≤ d) &&
    (!daad.beroepOpen ||
      if art2_35_beroepOpTijd daad bericht maandenVolgensStatuten ingesteld then beslist.any (· ≤ d)
      else (art2_35_laatsteBeroepsdag daad bericht maandenVolgensStatuten).any (· < d))

/-- Bij wie een ontzet lid in beroep gaat. -/
@[artikel "2:35" 4]
inductive Beroepsinstantie where
  | algemeneVergadering | anderOrgaan | derde
  deriving DecidableEq, Repr

/-- Art. 2:35 lid 4: beroep "op de algemene vergadering of een daartoe bij de statuten aangewezen orgaan of derde". `none`: er staat geen
beroep open. -/
@[artikel "2:35" 4]
def art2_35_beroepBij (daad : Lidmaatschapsdaad)
    (statutairAangewezen : Option Beroepsinstantie) : Option Beroepsinstantie :=
  if daad.beroepOpen then some (statutairAangewezen.getD .algemeneVergadering) else none

/-- Art. 2:35 lid 5: eindigt het lidmaatschap in de loop van het boekjaar, dan blijft de gehele jaarbijdrage verschuldigd tenzij de statuten
anders bepalen. Lid 6: de informatie over opzeggen is eenvoudig te raadplegen, en staat "opvallend" op de hoofdpagina van de website en
op bladzijde 1, 2 of 3 van het ledenblad. `website`: `none` is geen website, anders of zij er opvallend staat. `ledenblad`: `none` is
geen ledenblad, anders de bladzijde (0: nergens) en of zij daar opvallend staat. -/
@[artikel "2:35" 5, artikel "2:35" 6]
def art2_35_nevengevolgen (jaarbijdrage : Nat) (afwijkendeBijdrage : Option Nat) (eenvoudigTeRaadplegen : Bool)
    (website : Option Bool) (ledenblad : Option (Nat × Bool)) : Nat × Bool :=
  (afwijkendeBijdrage.getD jaarbijdrage, eenvoudigTeRaadplegen && website.all id &&
    ledenblad.all fun (bladzijde, opvallend) => opvallend && decide (1 ≤ bladzijde ∧ bladzijde ≤ 3))

/-- **Een lidmaatschap kun je niet verkopen.** Alleen als een lid-rechtspersoon door fusie of splitsing verdwijnt, gaat het over, tenzij
de statuten dat uitsluiten. Na een afsplitsing blijft de oude rechtspersoon zelf lid. -/
theorem art2_33_en_34_overgang :
    art2_33_toelating false true none = true ∧ art2_33_toelating false true (some false) = false ∧
    art2_34_overgang .overdracht 7 none = none ∧ art2_34_overgang .overdracht 7 (some (some 7)) = some 7 ∧
    art2_34_overgang (.fusieOfSplitsing true) 7 none = some 7 ∧
    art2_34_overgang (.fusieOfSplitsing false) 7 none = none ∧
    art2_34_overgang (.fusieOfSplitsing true) 7 (some none) = none := by decide

/-- **Wie mag opzeggen, mag nog niet ontzetten.** Dragen de statuten alleen de opzegging op aan de algemene vergadering, dan blijft de
ontzetting bij het bestuur. Een statutaire grond voor opzegging is geen grond voor ontzetting. Kleine letters op de website en een
vermelding op bladzijde vier zijn niet genoeg. -/
theorem art2_35_gronden :
    let zegtOp : Lidmaatschapsdaad := { soort := .opzegging, gronden := [.statutaireGrond] }
    let ontzet : Lidmaatschapsdaad := { soort := .ontzetting, gronden := [.normGeschonden] }
    art2_35_eindigt true false false none = true ∧ art2_35_eindigt true true false none = false ∧
    art2_35_eindigt false false true none = true ∧ art2_35_eindigt false false false (some zegtOp) = true ∧
    ({ zegtOp with opgedragenAan := some .algemeneVergadering } : Lidmaatschapsdaad).beeindigt = false ∧
    ({ zegtOp with opgedragenAan := some .algemeneVergadering, door :=
      .algemeneVergadering } : Lidmaatschapsdaad).beeindigt = true ∧
    ({ ontzet with door := .algemeneVergadering } : Lidmaatschapsdaad).beeindigt = false ∧ ontzet.beeindigt = true ∧
    ({ ontzet with gronden := [.statutaireGrond, .voldoetNietMeer, .voortzettingOnredelijk] } : Lidmaatschapsdaad).beeindigt = false ∧
    ({ ontzet with gronden := [.onredelijkBenadeeld] } : Lidmaatschapsdaad).beeindigt = true ∧
    ({ ontzet with gronden := [] } : Lidmaatschapsdaad).beeindigt = false ∧
    ({ ontzet with gronden := [.statutaireGrond, .normGeschonden] } : Lidmaatschapsdaad).beeindigt = true ∧
    art2_35_eindigt false false false (some { ontzet with beroepGegrond := true }) = false ∧
    ({ zegtOp with gronden := [.normGeschonden, .onredelijkBenadeeld] } : Lidmaatschapsdaad).beeindigt = false ∧
    ({ zegtOp with gronden := [.voldoetNietMeer] } : Lidmaatschapsdaad).beeindigt = true ∧
    ({ zegtOp with gronden := [.voortzettingOnredelijk] } : Lidmaatschapsdaad).beeindigt = true ∧
    art2_35_nevengevolgen 80 none true (some true) (some (3, true)) = (80, true) ∧
    art2_35_nevengevolgen 80 (some 40) true (some false) none = (40, false) ∧
    art2_35_nevengevolgen 80 none true none (some (4, true)) = (80, false) ∧
    art2_35_nevengevolgen 80 none true none (some (1, true)) = (80, true) ∧
    art2_35_nevengevolgen 80 none true none (some (1, false)) = (80, false) ∧
    art2_35_nevengevolgen 80 none true none (some (0, true)) = (80, false) ∧
    art2_35_nevengevolgen 80 none false none none = (80, false) ∧
    art2_35_nevengevolgen 80 none true none none = (80, true) := by decide

/-- Art. 2:36 lid 1 en 2: de dag waarop een opzegging het lidmaatschap doet eindigen: "het vroegst toegelaten tijdstip" op of na de dag
waartegen is opgezegd. Toegelaten zijn het einde van het lopende boekjaar bij vier weken opzegtermijn (28 dagen, zonder de Algemene
termijnenwet), of in plaats daarvan de dagen die de statuten noemen (`statutaireDagen`), en in ieder geval het einde van elk later
boekjaar. Kan voortduren redelijkerwijs niet worden gevergd, dan kan het ook onmiddellijk of op elke latere dag.
`none`: er zijn te weinig `latereEinden` gegeven. -/
@[artikel "2:36" 1, artikel "2:36" 2]
def art2_36_reguliereOpzegging (ontvangen opgezegdTegen eindeBoekjaar : Dag) (latereEinden : List Dag)
    (statutaireDagen : Option (List Dag)) (voortzettingOnredelijk : Bool) : Option Dag :=
  let vroegst := max ontvangen opgezegdTegen
  let gewoon := if ontvangen + 28 ≤ eindeBoekjaar then [eindeBoekjaar] else []
  let onmiddellijk := if voortzettingOnredelijk then [vroegst] else []
  ((onmiddellijk ++ statutaireDagen.getD gewoon ++ latereEinden).filter (vroegst ≤ ·)).min?

/-- Waar een besluit over gaat, voor het lid dat daarom weg wil. -/
@[artikel "2:36" 3, artikel "2:36" 4]
inductive Ledenbesluit where
  /-- Beperking van rechten of verzwaring van verplichtingen. `geldelijk`: het gaat om geldelijke rechten en verplichtingen.
  `nauwkeurigOmschreven`: de statuten omschrijven juist deze nauwkeurig en ontzeggen daarvoor de opzegging. -/
  | beperkingOfVerzwaring (geldelijk nauwkeurigOmschreven : Bool)
  | omzettingFusieOfSplitsing
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:36 lid 3 en 4: het lid kan "met onmiddellijke ingang" opzeggen binnen een maand. Bij een beperking of verzwaring begint die
maand als het besluit hem "is bekend geworden of medegedeeld", tenzij de statuten het recht ontzeggen: voor nauwkeurig omschreven rechten
en verplichtingen, of in het algemeen (`geldelijkUitgesloten`) alleen voor geldelijke. Bij omzetting, fusie of splitsing telt alleen de
mededeling en is geen uitsluiting mogelijk. -/
@[artikel "2:36" 3, artikel "2:36" 4]
def art2_36_onmiddellijk (b : Ledenbesluit) (geldelijkUitgesloten : Bool) (bekendGeworden medegedeeld : Option Dag)
    (opzegging : Dag) : Bool :=
  let begin_ := match b with
    | .beperkingOfVerzwaring geldelijk omschreven =>
      if omschreven || (geldelijk && geldelijkUitgesloten) then none
      else (bekendGeworden.toList ++ medegedeeld.toList).min?
    | .omzettingFusieOfSplitsing => medegedeeld
    | .anders => none
  begin_.any fun k => decide (k ≤ opzegging) &&
    (AlgemeneTermijnenwet.einddag k (.maanden 1)).any (opzegging ≤ ·)

/-- Art. 2:36 lid 3, slot van de eerste zin: zegt het lid zo op, dan is het besluit "niet op hem van toepassing". Lid 4 zegt dat niet. -/
@[artikel "2:36" 3]
def art2_36_besluitGeldtVoorLid (b : Ledenbesluit) (geldelijkUitgesloten : Bool)
    (bekendGeworden medegedeeld : Option Dag)
    (opzegging : Option Dag) : Bool :=
  b == .omzettingFusieOfSplitsing || !opzegging.any
    (art2_36_onmiddellijk b geldelijkUitgesloten bekendGeworden medegedeeld)

/-- **Wie tegen een latere dag opzegt, blijft tot die dag lid.** Bij 27 dagen is het te laat voor dit boekjaar en eindigt het lidmaatschap
een jaar later; bij 28 dagen kan het nog. Een opzegging tegen 31 december 2028 werkt niet al in 2027. Kan voortduren niet worden gevergd,
dan kan het meteen, maar wie een latere dag kiest, houdt die. Ruimere statuten helpen, strengere houden het volgende boekjaareinde niet tegen. -/
theorem art2_36_regulier :
    let e2026 := art2_10a_eindeBoekjaar 2026 none
    let later := [art2_10a_eindeBoekjaar 2027 none, art2_10a_eindeBoekjaar 2028 none]
    let juni := Datum.nr ⟨2026, 6, 1⟩
    art2_36_reguliereOpzegging (e2026 - 27) e2026 e2026 later none false = some (Datum.nr ⟨2027, 12, 31⟩) ∧
    art2_36_reguliereOpzegging (e2026 - 28) e2026 e2026 later none false = some e2026 ∧
    art2_36_reguliereOpzegging juni (juni + 30) e2026 later none false = some e2026 ∧
    art2_36_reguliereOpzegging juni (Datum.nr ⟨2028, 12, 31⟩) e2026 later none false = some
      (Datum.nr ⟨2028, 12, 31⟩) ∧
    art2_36_reguliereOpzegging juni juni e2026 later none true = some juni ∧
    art2_36_reguliereOpzegging juni (juni + 60) e2026 later none true = some (juni + 60) ∧
    art2_36_reguliereOpzegging juni juni e2026 later (some [juni + 30]) false = some (juni + 30) ∧
    art2_36_reguliereOpzegging juni juni e2026 later (some []) false = some
      (Datum.nr ⟨2027, 12, 31⟩) := by decide +kernel

/-- **Een algemene uitsluiting werkt alleen voor geld.** Een lid dat een recht verliest, kan dan nog weg, en het besluit geldt niet voor
hem. Wie van een fusie alleen heeft gehoord, moet op de mededeling wachten; daarna kan geen statuut hem tegenhouden, maar de fusie gaat
ook voor hem door. -/
theorem art2_36_onmiddellijkeOpzegging :
    let d := Datum.nr ⟨2026, 9, 1⟩
    art2_36_onmiddellijk (.beperkingOfVerzwaring true false) true none (some d) d = false ∧
    art2_36_onmiddellijk (.beperkingOfVerzwaring true false) false none (some d) d = true ∧
    art2_36_onmiddellijk (.beperkingOfVerzwaring false false) true none (some d) d = true ∧
    art2_36_onmiddellijk (.beperkingOfVerzwaring false true) false none (some d) d = false ∧
    art2_36_onmiddellijk (.beperkingOfVerzwaring false false) false (some d) none (Datum.nr ⟨2026, 10, 1⟩) = true ∧
    art2_36_onmiddellijk (.beperkingOfVerzwaring false false) false (some d) (some (d + 20))
      (Datum.nr ⟨2026, 10, 2⟩) = false ∧
    art2_36_onmiddellijk .omzettingFusieOfSplitsing true (some d) none d = false ∧
    art2_36_onmiddellijk .omzettingFusieOfSplitsing true (some d) (some (d + 20)) (Datum.nr ⟨2026, 10, 2⟩) = true ∧
    art2_36_onmiddellijk .anders false (some d) (some d) d = false ∧
    art2_36_besluitGeldtVoorLid (.beperkingOfVerzwaring false false) true none (some d) (some d) = false ∧
    art2_36_besluitGeldtVoorLid (.beperkingOfVerzwaring false false) true none (some d) none = true ∧
    art2_36_besluitGeldtVoorLid (.beperkingOfVerzwaring true false) true none (some d) (some d) = true ∧
    art2_36_besluitGeldtVoorLid .omzettingFusieOfSplitsing false none (some d) (some d) = true := by decide +kernel

/-- Hoe iemand in het bestuur van een vereniging komt. -/
@[artikel "2:37" 1, artikel "2:37" 2, artikel "2:37" 3]
structure Verenigingsbenoeming where
  isLid : Bool := true
  /-- De statuten laten bestuurders van buiten de leden toe. -/
  statutenBuitenLeden : Bool := false
  doorVergadering : Bool := true
  /-- De statuten regelen de benoeming anders, en elk lid kan "middellijk of onmiddellijk" aan de stemming deelnemen. -/
  andersMetDeelnameElkLid : Bool := false
  /-- Anderen dan de leden benoemen hem. -/
  doorDerde : Bool := false
  statutenLatenDerdeToe : Bool := false
  /-- Het aantal zetels dat zo door anderen wordt gevuld, en het hele aantal. -/
  zetelsDoorDerden : Nat := 0
  zetels : Nat := 1
  deriving DecidableEq, Repr

/-- Art. 2:37 lid 1–3: bestuurders komen uit de leden behoudens statutaire uitzondering. De algemene vergadering benoemt, of de leden
stemmen op een andere statutaire wijze. Anderen dan de leden benoemen "minder dan de helft". -/
@[artikel "2:37" 1, artikel "2:37" 2, artikel "2:37" 3]
def art2_37_benoeming (b : Verenigingsbenoeming) : Bool :=
  (b.isLid || b.statutenBuitenLeden) &&
    (if b.doorDerde then b.statutenLatenDerdeToe && decide (2 * b.zetelsDoorDerden < b.zetels)
    else b.doorVergadering || b.andersMetDeelnameElkLid)

/-- Een stemming om een bindende voordracht opzij te zetten. -/
@[artikel "2:37" 4]
structure Doorbraakstemming where
  voor : Nat
  uitgebracht : Nat
  /-- Het aantal stemmen dat op deze vergadering volgens de statuten moet kunnen worden uitgebracht. -/
  quorum : Nat := 0
  /-- De stemmen die alle stemgerechtigden samen hebben, en die op deze vergadering kunnen worden uitgebracht. -/
  maximaal : Nat
  mogelijk : Nat
  deriving DecidableEq, Repr

/-- Art. 2:37 lid 4: het besluit met "ten minste twee derden van de uitgebrachte stemmen" ontneemt de voordracht haar bindend karakter.
Een statutair quorum "mag niet hoger worden gesteld dan twee derden" van alle stemmen; een hoger quorum telt als het hoogste toegelaten
aantal, naar beneden afgerond. -/
@[artikel "2:37" 4]
def Doorbraakstemming.doorbreekt (s : Doorbraakstemming) : Bool :=
  decide (0 < s.uitgebracht ∧ 2 * s.uitgebracht ≤ 3 * s.voor ∧ min s.quorum (2 * s.maximaal / 3) ≤ s.mogelijk)

/-- Art. 2:37 lid 4: de kandidaat is benoemd. Zolang de voordracht bindt, kan alleen iemand van de voordracht worden benoemd, en noemt zij
één kandidaat, dan is die met elk besluit over de voordracht benoemd. `verkozen`: de vergadering koos hem. -/
@[artikel "2:37" 4]
def art2_37_benoemdOpVoordracht (bindendInStatuten opVoordracht : Bool) (kandidaten : Nat)
    (doorbraak : Option Doorbraakstemming)
    (besluitGenomen verkozen : Bool) : Bool :=
  besluitGenomen && if bindendInStatuten && !doorbraak.any (·.doorbreekt) then opVoordracht &&
    (kandidaten == 1 || verkozen) else verkozen

/-- Art. 2:37 lid 5: een statutaire minimumdrempel voor het voordragen van
kandidaten bedraagt hoogstens één vijfde van de kiezers en voor benoeming
hoogstens twee derde van de uitgebrachte stemmen. -/
@[artikel "2:37" 5]
def art2_37_drempels (nodigVoorVoordracht aantalKiezers stemmenNodig uitgebracht : Nat) : Bool :=
  decide (5 * nodigVoorVoordracht ≤ aantalKiezers ∧ 3 * stemmenNodig ≤ 2 * uitgebracht)

/-- Art. 2:37 lid 5: bij een benoeming buiten vergadering kunnen zoveel leden samen een kandidaat stellen. Zonder statutaire drempel kan elk
lid dat; een drempel boven een vijfde van de kiezers telt als het hoogste toegelaten aantal, naar beneden afgerond. -/
@[artikel "2:37" 5]
def art2_37_kanKandidaatStellen (leden aantalKiezers : Nat) (statutairNodig : Option Nat) : Bool :=
  decide (0 < leden ∧ min (statutairNodig.getD 1) (aantalKiezers / 5) ≤ leden)

/-- Art. 2:37 lid 6 en 7: het orgaan dat benoemde, kan te allen tijde ontslaan of schorsen.
De rechter kan de arbeidsovereenkomst met de bestuurder niet herstellen.
Het bestuur verdeelt de drie functies uit eigen midden behoudens statutaire afwijking. -/
@[artikel "2:37" 6, artikel "2:37" 7]
def art2_37_ontslagEnFuncties (door benoemer : OrgaanVereniging)
    (statutenRegelenFunctiesAnders : Bool) : Bool × Bool × Bool :=
  (door == benoemer, false, !statutenRegelenFunctiesAnders)

/-- **Een te hoog quorum maakt een voordracht niet onaantastbaar.** Precies twee derde van de stemmen volstaat. Vragen de statuten 11 van de
15 of 16 stemmen, dan is 10 genoeg en 9 niet. Eén naam op de lijst is met elk besluit benoemd; wie niet op de lijst staat, alleen na een doorbraak. -/
theorem art2_37_voordracht :
    let s : Doorbraakstemming := { voor := 6, uitgebracht := 9, quorum := 10, maximaal := 15, mogelijk := 10 }
    s.doorbreekt = true ∧ ({ s with voor := 5 } : Doorbraakstemming).doorbreekt = false ∧
    ({ s with quorum := 11 } : Doorbraakstemming).doorbreekt = true ∧
    ({ s with quorum := 11, mogelijk := 9 } : Doorbraakstemming).doorbreekt = false ∧
    ({ s with quorum := 9, mogelijk := 9 } : Doorbraakstemming).doorbreekt = true ∧
    ({ s with quorum := 11, maximaal := 16 } : Doorbraakstemming).doorbreekt = true ∧
    ({ s with voor := 1, uitgebracht := 1 } : Doorbraakstemming).doorbreekt = true ∧
    ({ s with voor := 0, uitgebracht := 0 } : Doorbraakstemming).doorbreekt = false ∧
    ({ s with quorum := 11, maximaal := 16, mogelijk := 9 } : Doorbraakstemming).doorbreekt = false ∧
    art2_37_benoemdOpVoordracht true true 1 none true false = true ∧
    art2_37_benoemdOpVoordracht true true 1 none false false = false ∧
    art2_37_benoemdOpVoordracht true true 1 (some s) true false = false ∧
    art2_37_benoemdOpVoordracht true true 2 none true false = false ∧
    art2_37_benoemdOpVoordracht true true 2 none true true = true ∧
    art2_37_benoemdOpVoordracht false true 1 none true false = false ∧
    art2_37_benoemdOpVoordracht true false 2 none true true = false ∧
    art2_37_benoemdOpVoordracht true false 2 (some s) true true = true := by decide

/-- **Precies de helft van het bestuur door buitenstaanders is te veel.** Een lid alleen kan een kandidaat stellen, tenzij de statuten meer
leden vragen; vragen zij er drie op tien kiezers, dan zijn twee genoeg, en van zes kiezers kan er altijd één dat. -/
theorem art2_37_benoemen :
    let derde : Verenigingsbenoeming :=
      { doorDerde := true, statutenLatenDerdeToe := true, zetelsDoorDerden := 1, zetels := 3 }
    art2_37_benoeming derde = true ∧ art2_37_benoeming { derde with zetelsDoorDerden := 2, zetels := 4 } = false ∧
    art2_37_benoeming { derde with statutenLatenDerdeToe := false } = false ∧
    art2_37_benoeming { derde with isLid := false } = false ∧
    art2_37_benoeming { isLid := false, statutenBuitenLeden := true } = true ∧
    art2_37_benoeming { doorVergadering := false } = false ∧
    art2_37_benoeming { doorVergadering := false, andersMetDeelnameElkLid := true } = true ∧
    art2_37_drempels 2 10 6 9 = true ∧ art2_37_drempels 3 10 6 9 = false ∧ art2_37_drempels 2 10 7 9 = false ∧
    art2_37_kanKandidaatStellen 1 10 none = true ∧ art2_37_kanKandidaatStellen 1 10 (some 2) = false ∧
    art2_37_kanKandidaatStellen 1 6 (some 2) = true ∧ art2_37_kanKandidaatStellen 0 4 (some 2) = false ∧
    art2_37_kanKandidaatStellen 2 10 (some 3) = true ∧ art2_37_kanKandidaatStellen 0 10 none = false ∧
    art2_37_ontslagEnFuncties .bestuur .algemeneVergadering false = (false, false, true) ∧
    art2_37_ontslagEnFuncties .algemeneVergadering .algemeneVergadering true = (true, false, false) := by decide

/-- Iemand die naar de algemene vergadering van een vereniging wil. -/
@[artikel "2:38" 1, artikel "2:38" 3, artikel "2:39" 1]
structure AlvDeelnemer where
  isLid : Bool := true
  geschorst : Bool := false
  /-- Deze vergadering behandelt het besluit tot zijn schorsing. -/
  schorsingWordtBehandeld : Bool := false
  /-- De statuten laten haar uit afgevaardigden bestaan (art. 2:39 lid 1): `some`, met of hij er een is. -/
  afgevaardigde : Option Bool := none
  /-- Hij hoort bij een ander orgaan en de statuten geven zulke personen stemrecht (lid 3). -/
  anderOrgaanMetStatutairStemrecht : Bool := false
  /-- "De statuten kunnen aan bepaalde leden meer dan één stem toekennen." -/
  statutaireStemmen : Option Nat := none
  /-- Hij is bestuurder of commissaris (art. 2:44 lid 8 en 2:47 lid 9). -/
  bestuurderOfCommissaris : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:38 lid 1 en 3 en 2:39 lid 1: zijn aantal stemmen. Leden die niet zijn geschorst hebben "ieder één stem", of meer volgens de
statuten; bestaat de vergadering uit afgevaardigden, dan stemmen die in plaats van de leden. Wie geen lid is (of geen afgevaardigde),
stemt alleen als de statuten zijn orgaan stemrecht geven. -/
@[artikel "2:38" 1, artikel "2:38" 3, artikel "2:39" 1]
def AlvDeelnemer.stemmen (a : AlvDeelnemer) : Nat :=
  if a.afgevaardigde.getD a.isLid then (if a.geschorst then 0 else max 1 (a.statutaireStemmen.getD 1))
  else if a.anderOrgaanMetStatutairStemrecht && !a.geschorst then 1 else 0

/-- Art. 2:38 lid 1: een geschorst lid is bevoegd het woord te voeren over zijn schorsing. -/
@[artikel "2:38" 1]
def AlvDeelnemer.spreektOverSchorsing (a : AlvDeelnemer) : Bool := a.isLid && a.geschorst && a.schorsingWordtBehandeld

/-- Art. 2:38 lid 1, 2:44 lid 8 en 2:47 lid 9: hij heeft toegang: met stemrecht, als bestuurder of commissaris om raad te geven, of als
geschorst lid wanneer zijn schorsing wordt behandeld. -/
@[artikel "2:38" 1, artikel "2:44" 8, artikel "2:47" 9]
def AlvDeelnemer.heeftToegang (a : AlvDeelnemer) : Bool :=
  decide (0 < a.stemmen) || a.bestuurderOfCommissaris || a.spreektOverSchorsing

/-- Art. 2:38 lid 3: de stemmen die niet-leden samen uitbrengen, zijn "niet meer … dan de helft" van die van de leden. De grens raakt hun
toegang en stemrecht zelf niet. -/
@[artikel "2:38" 3, artikel "2:39" 1]
def art2_38_lid3_binnenGrens (stemmenNietLeden stemmenLeden : Nat) : Bool := decide
    (2 * stemmenNietLeden ≤ stemmenLeden)

/-- Art. 2:38 lid 4 en 5: een stemgerechtigde machtigt een andere stemgerechtigde, op schrift of elektronisch vastgelegd, tenzij de
statuten anders bepalen. -/
@[artikel "2:38" 4, artikel "2:38" 5]
def art2_38_volmacht (gever ontvanger : AlvDeelnemer)
    (schriftelijk elektronischVastgelegd statutenAnders : Bool) : Bool :=
  decide (0 < gever.stemmen ∧ 0 < ontvanger.stemmen) && (schriftelijk || elektronischVastgelegd) && !statutenAnders

/-- Een voorwaarde voor het gebruik van het elektronische communicatiemiddel (art. 2:38 lid 9 en 5:127 lid 10). -/
@[artikel "2:38" 9, artikel "5:127" 10]
structure Communicatievoorwaarde where
  /-- Zij is "bij de statuten" gesteld; anders op een andere manier: sinds 2027 mag dat iedereen die erover gaat, tot dan alleen "krachtens de statuten". -/
  inStatutenZelf : Bool := false
  bijOproepingBekend : Bool := false
  /-- De stemgerechtigde voldoet eraan. -/
  voldaan : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:38 lid 9: de voorwaarde staat niet in de weg: er is aan voldaan, of zij is niet bij de statuten gesteld en ook niet "bij de
oproeping bekend gemaakt". -/
@[artikel "2:38" 9, artikel "5:127" 10]
def Communicatievoorwaarde.houdtNietTegen (v : Communicatievoorwaarde) : Bool := v.voldaan ||
  !(v.inStatutenZelf || v.bijOproepingBekend)

/-- Art. 2:38 lid 6: mag de vergadering van een vereniging in deze vorm? De algemene vergadering kan wie haar bijeenroept machtigen om te bepalen dat zij ook of alleen digitaal is, "tenzij de statuten anders
bepalen" (`statuten`: wat zij voor deze vorm bepalen, toelaten of verbieden). Een zaal kan altijd. -/
@[artikel "2:38" 6]
def art2_38_toegestaan (statuten : Option Bool) (gemachtigdDoorVergadering : Bool) (v : Toegangsvorm) : Bool := v == .fysiek || statuten.getD gemachtigdDoorVergadering

/-- Art. 2:38 lid 6, 7 en 9: iemand kan op afstand meedoen: de vergadering mag in deze vorm, het middel voldoet, en geen voorwaarde staat in de weg. -/
@[artikel "2:38" 6, artikel "2:38" 7, artikel "2:38" 9]
def art2_38_opAfstand (statuten : Option Bool) (gemachtigdDoorVergadering : Bool) (v : Toegangsvorm) (m : Vergadermiddel) (metStemrecht : Bool) (voorwaarden : List Communicatievoorwaarde) : Bool :=
  v.elektronisch && art2_38_toegestaan statuten gemachtigdDoorVergadering v && m.voldoet metStemrecht && voorwaarden.all (·.houdtNietTegen)

/-- Art. 2:38 lid 10, 2:227a lid 1, tweede zin (via art. 2:53a lid 3 ook voor de coöperatie) en 5:127 lid 11: de oproeping zegt genoeg over de vorm: is de vergadering ook of alleen digitaal, dan vermeldt zij hoe je deelneemt en hoe je elektronisch stemt. -/
@[artikel "2:38" 10, artikel "2:53a" 3, artikel "2:227a" 1, artikel "5:127" 11]
def oproepingNoemtProcedure (v : Toegangsvorm) (deelname stemmen : Bool) : Bool := !v.elektronisch || (deelname && stemmen)

/-- Art. 2:38 lid 8 en 9: een elektronische stem vooraf telt mee als de statuten dat bepalen, "niet eerder dan op de dertigste dag voor
die van de vergadering". De eisen van lid 7 gelden alleen "voor de toepassing van lid 6". Voor de vereniging van eigenaars staat hetzelfde in art. 5:127 lid 9 en 10. -/
@[artikel "2:38" 8, artikel "2:38" 9, artikel "5:127" 9, artikel "5:127" 10]
def art2_38_voorafStem (statutenStaanToe : Bool) (voorwaarden : List Communicatievoorwaarde)
    (dagenVoorVergadering : Nat) : Bool :=
  statutenStaanToe && voorwaarden.all (·.houdtNietTegen) && decide (dagenVoorVergadering ≤ 30)

/-- **Een geschorst lid mag meepraten over zijn schorsing, maar niet stemmen.** Bestaat de vergadering uit afgevaardigden, dan heeft een
gewoon lid geen toegang; een bestuurder wel, om raad te geven, ook als hij geen lid is en niet stemt. De halve-stemmengrens voor buitenstaanders ontneemt niemand zijn toegang. Machtigen kan alleen tussen
stemgerechtigden. -/
theorem art2_38_wieStemt :
    let g : AlvDeelnemer := { geschorst := true }
    let rvc : AlvDeelnemer := { isLid := false, anderOrgaanMetStatutairStemrecht := true }
    AlvDeelnemer.stemmen {} = 1 ∧ AlvDeelnemer.stemmen { statutaireStemmen := some 3 } = 3 ∧
    AlvDeelnemer.stemmen { statutaireStemmen := some 0 } = 1 ∧
    g.heeftToegang = false ∧ ({ g with schorsingWordtBehandeld := true } : AlvDeelnemer).heeftToegang = true ∧
    ({ g with schorsingWordtBehandeld := true } : AlvDeelnemer).spreektOverSchorsing = true ∧
    ({ g with schorsingWordtBehandeld := true } : AlvDeelnemer).stemmen = 0 ∧ g.spreektOverSchorsing = false ∧
    AlvDeelnemer.heeftToegang { afgevaardigde := some false } = false ∧
    AlvDeelnemer.stemmen { afgevaardigde := some true } = 1 ∧
    AlvDeelnemer.stemmen { afgevaardigde := some false, anderOrgaanMetStatutairStemrecht := true } = 1 ∧
    rvc.stemmen = 1 ∧ rvc.heeftToegang = true ∧ AlvDeelnemer.heeftToegang { isLid := false } = false ∧
    AlvDeelnemer.heeftToegang { isLid := false, bestuurderOfCommissaris := true } = true ∧
    AlvDeelnemer.stemmen { isLid := false, bestuurderOfCommissaris := true } = 0 ∧
    AlvDeelnemer.heeftToegang { afgevaardigde := some false, bestuurderOfCommissaris := true } = true ∧
    art2_38_lid3_binnenGrens 5 10 = true ∧ art2_38_lid3_binnenGrens 6 10 = false ∧
    art2_38_volmacht {} rvc false true false = true ∧
    art2_38_volmacht {} { isLid := false } true false false = false ∧
    art2_38_volmacht g {} true false false = false ∧ art2_38_volmacht {} {} false false false = false ∧
    art2_38_volmacht {} {} true false true = false := by decide

/-- **Een webformulier vooraf hoeft geen livestream te hebben.** Vooraf stemmen kan vanaf de dertigste dag, op de eenendertigste nog niet.
Een technische eis die niet in de statuten staat, geldt alleen als de oproeping haar noemt. -/
theorem art2_38_vooraf : let eis : Communicatievoorwaarde := {}
    art2_38_voorafStem true [] 30 = true ∧ art2_38_voorafStem true [] 31 = false ∧
    art2_38_voorafStem false [] 5 = false ∧
    art2_38_voorafStem true [eis] 5 = true ∧
    art2_38_voorafStem true [{ eis with bijOproepingBekend := true }] 5 = false ∧
    art2_38_voorafStem true [{ eis with bijOproepingBekend := true, voldaan := true }] 5 = true ∧
    art2_38_voorafStem true [{ eis with inStatutenZelf := true }] 5 = false := by decide

/-- **Een bestuur kan de ledenvergadering niet op eigen gezag online houden: de leden moeten het daartoe machtigen.** De statuten kunnen het verbieden, of zelf toelaten. -/
theorem art2_38_ledenBeslissen (g : Bool) (v : Toegangsvorm) (h : v.elektronisch = true) : art2_38_toegestaan none g v = g ∧ art2_38_toegestaan (some false) g v = false ∧
    art2_38_toegestaan (some true) g v = true ∧ art2_38_toegestaan (some false) false .fysiek = true := by cases v <;> cases g <;> simp_all [art2_38_toegestaan, Toegangsvorm.elektronisch]

/-- **Wie online meedoet, moet kunnen stemmen en meepraten, en de oproeping zegt hoe.** Een niet gehaalde eis houdt iemand alleen tegen als hij in de statuten of de oproeping stond. -/
theorem art2_38_online : let m : Vergadermiddel := {}; let eis : Communicatievoorwaarde := {}
    art2_38_opAfstand none true .hybride m true [] = true ∧ art2_38_opAfstand none true .digitaal m true [] = true ∧ art2_38_opAfstand none true .fysiek m true [] = false ∧ art2_38_opAfstand none false .digitaal m true [] = false ∧
    art2_38_opAfstand none true .digitaal { m with beraadslaagt := false } true [] = false ∧ art2_38_opAfstand none true .digitaal { m with stemt := false } false [] = true ∧ art2_38_opAfstand none true .digitaal { m with stemt := false } true [] = false ∧
    art2_38_opAfstand none true .digitaal m true [eis] = true ∧ art2_38_opAfstand none true .digitaal m true [{ eis with bijOproepingBekend := true }] = false ∧
    oproepingNoemtProcedure .digitaal true false = false ∧ oproepingNoemtProcedure .hybride false true = false ∧ oproepingNoemtProcedure .hybride true true = true ∧ oproepingNoemtProcedure .fysiek false false = true := by decide

/-- Een vereniging die de statuten alsnog in een akte opneemt, moet ook de
wettelijke inhoudseisen naleven. Een Friese akte buiten Fryslân is gebrekkig. -/
theorem art2_28_latereAkte :
    let s : Statuten := ⟨some "Vereniging", some "Leeuwarden", some "Sport", true, true, true, true⟩
    art2_28_statutenInAkte true false true false true true true true s 500 = (true, 0) ∧
    art2_28_statutenInAkte true false true false true false true true s 500 = (false, 500) ∧
    (art2_28_statutenInAkte true false false true false false false false s 0).1 = false ∧
    (art2_28_statutenInAkte true true true true false false false false s 0).1 = false ∧
    art2_28_statutenInAkte true false true true false true false false
      { s with bestemmingSaldo := false } 500 = (false, 500) := by decide

/-- **Wie zijn beroep wint, mag meteen weer meedoen; wie verliest, is dan pas geen lid meer.** De schorsing loopt tijdens de beroepstermijn
en het beroep, en stopt met de beslissing. Zonder beroep eindigt het lidmaatschap na de laatste dag. Een bericht zonder redenen laat de
termijn niet lopen, maar wie dan of vóór de brief al in beroep gaat, is ook geschorst tot de beslissing. Een kortere termijn in de statuten telt als een maand; een langere eindigt ook op een zaterdag. Tegen een
opzegging, en tegen een ontzetting die de statuten aan de algemene vergadering opdragen, staat dit beroep niet open. -/
theorem art2_35_beroepNaOntzetting :
    let d := Datum.nr ⟨2026, 12, 1⟩
    let o : Lidmaatschapsdaad := { soort := .ontzetting, gronden := [.normGeschonden] }
    let alv : Lidmaatschapsdaad := { o with door := .algemeneVergadering, opgedragenAan := some .algemeneVergadering }
    let b : Option Ontzettingsbericht := some { ontvangen := d }
    art2_35_laatsteBeroepsdag o b 0 = some (Datum.nr ⟨2027, 1, 4⟩) ∧
    art2_35_laatsteBeroepsdag o b 1 = some (Datum.nr ⟨2027, 1, 4⟩) ∧
    art2_35_laatsteBeroepsdag o b 2 = some (Datum.nr ⟨2027, 2, 1⟩) ∧
    art2_35_beroepOpTijd o b 0 (some (Datum.nr ⟨2027, 1, 4⟩)) = true ∧
    art2_35_geschorst o b 0 none none (Datum.nr ⟨2027, 1, 4⟩) = true ∧
    art2_35_geschorst o b 0 (some (d + 2)) (some (d + 9)) (d + 9) = false ∧
    art2_35_geschorst o b 0 (some (Datum.nr ⟨2027, 1, 5⟩)) none (Datum.nr ⟨2027, 1, 6⟩) = false ∧
    art2_35_laatsteBeroepsdag o (some { ontvangen := Datum.nr ⟨2026, 12, 6⟩ }) 2 = some (Datum.nr ⟨2027, 2, 6⟩) ∧
    ({ o with door := .algemeneVergadering } : Lidmaatschapsdaad).beroepOpen = true ∧
    ({ o with opgedragenAan := some .algemeneVergadering } : Lidmaatschapsdaad).beroepOpen = true ∧
    art2_35_ontzettingDefinitief o d b 0 none none (Datum.nr ⟨2027, 1, 4⟩) = false ∧
    art2_35_ontzettingDefinitief o d b 0 none none (Datum.nr ⟨2027, 1, 5⟩) = true ∧
    art2_35_ontzettingDefinitief o d b 0 (some (d + 2)) none (Datum.nr ⟨2027, 3, 1⟩) = false ∧
    art2_35_ontzettingDefinitief o d b 0 (some (d + 2)) (some (d + 9)) (d + 8) = false ∧
    art2_35_ontzettingDefinitief o d b 0 (some (d + 2)) (some (d + 9)) (d + 9) = true ∧
    art2_35_ontzettingDefinitief { o with beroepGegrond := true } d b 0 (some (d + 2)) (some (d + 9)) (d + 90) = false ∧
    art2_35_ontzettingDefinitief alv d none 0 none none d = true ∧
    art2_35_ontzettingDefinitief alv d none 0 none none (d - 1) = false ∧
    art2_35_ontzettingDefinitief o d none 0 none none (d + 90) = false ∧
    art2_35_ontzettingDefinitief { alv with soort := .opzegging, gronden := [.statutaireGrond] } d none 0 none none d = false ∧
    art2_35_beroepOpTijd o b 0 (some d) = true ∧ art2_35_beroepOpTijd o b 0 (some (Datum.nr ⟨2027, 1, 5⟩)) = false ∧
    art2_35_beroepOpTijd alv b 0 (some d) = false ∧
    art2_35_beroepOpTijd { o with soort := .opzegging } b 0 (some d) = false ∧
    art2_35_laatsteBeroepsdag o (some { ontvangen := d, metRedenen := false }) 0 = none ∧
    art2_35_laatsteBeroepsdag o (some { ontvangen := d, schriftelijk := false }) 0 = none ∧
    art2_35_geschorst o b 0 none none d = true ∧ art2_35_geschorst o b 0 none none (Datum.nr ⟨2027, 1, 5⟩) = false ∧
    art2_35_geschorst o b 0 (some (d + 2)) none (Datum.nr ⟨2027, 3, 1⟩) = true ∧
    art2_35_geschorst o b 0 (some (d + 2)) (some (d + 9)) (d + 8) = true ∧
    art2_35_geschorst o b 0 (some (d + 2)) (some (d + 9)) (d + 10) = false ∧
    art2_35_geschorst alv b 0 none none d = false ∧ art2_35_geschorst alv b 0 (some d) none d = false ∧
    art2_35_geschorst o b 0 (some (d - 3)) none (d - 4) = false ∧ art2_35_geschorst o b 0 (some (d - 3)) none (d - 3) = true ∧
    art2_35_ontzettingDefinitief o (d - 5) b 0 (some (d - 3)) (some (d + 1)) d = false ∧
    art2_35_ontzettingDefinitief o (d - 5) b 0 (some (d - 3)) (some (d + 1)) (d + 1) = true ∧
    (let zonderReden : Option Ontzettingsbericht := some { ontvangen := d, metRedenen := false }
    art2_35_geschorst o zonderReden 0 none none d = false ∧
    art2_35_geschorst o zonderReden 0 (some (d + 50)) none (d + 60) = true ∧
    art2_35_geschorst o zonderReden 0 (some (d + 50)) (some (d + 70)) (d + 70) = false ∧
    art2_35_ontzettingDefinitief o d zonderReden 0 (some (d + 50)) none (d + 69) = false ∧
    art2_35_ontzettingDefinitief o d zonderReden 0 (some (d + 50)) (some (d + 70)) (d + 70) = true ∧
    art2_35_geschorst o none 0 (some d) none d = true) ∧
    art2_35_beroepBij o none = some .algemeneVergadering ∧ art2_35_beroepBij o (some .derde) = some .derde ∧
    art2_35_beroepBij alv (some .derde) = none := by decide +kernel

/-- Art. 2:30 lid 3: het bestuur kan de vereniging zonder akte inschrijven.
Zijn de statuten op schrift gesteld, dan moet daarbij een afschrift worden neergelegd. -/
@[artikel "2:30" 3]
def art2_30_magInschrijven (statutenOpSchrift afschriftNeergelegd : Bool) : Bool :=
  !statutenOpSchrift || afschriftNeergelegd

/-- Art. 2:38 lid 2 en 2:41 lid 3: wie de algemene vergadering voorzit: de voorzitter van het bestuur of zijn vervanger, tenzij de statuten
anders bepalen. Riepen verzoekers haar zelf bijeen, dan kunnen zij een ander aanwijzen. Voor de secretaris en de notulen geldt hetzelfde. -/
@[artikel "2:38" 2, artikel "2:41" 3]
def art2_38_leider (uitBestuur : Nat) (volgensStatuten : Option Nat) (verzoekersRiepenBijeen : Bool)
    (aangewezenDoorVerzoekers : Option Nat) : Nat :=
  let gewoon := volgensStatuten.getD uitBestuur
  if verzoekersRiepenBijeen then aangewezenDoorVerzoekers.getD gewoon else gewoon

/-- Bij schriftelijke statuten is een afschrift nodig voor de facultatieve
inschrijving. **Leden die zelf een vergadering bijeenroepen, hoeven de voorzitter van het bestuur niet te dulden**; bij een gewone
vergadering helpt hun aanwijzing niet. -/
theorem art2_30_en_38_statuten :
    art2_30_magInschrijven true false = false ∧ art2_30_magInschrijven false false = true ∧
    art2_38_leider 1 none false (some 3) = 1 ∧ art2_38_leider 1 (some 2) false none = 2 ∧
    art2_38_leider 1 (some 2) true (some 3) = 3 ∧ art2_38_leider 1 none true none = 1 := by decide

end Wetgeving.BurgerlijkWetboek
