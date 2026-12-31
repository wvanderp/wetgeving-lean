import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring

/-!
# Burgerlijk Wetboek Boek 7, titel 7, afdeling 1: de overeenkomst van opdracht (art. 7:400 lid 2 tot en met 7:413)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De omschrijving van de opdracht (art. 7:400 lid 1) staat in `Overeenkomsten.lean`. Dit bestand bevat de regels van de opdrachtnemer
en de opdrachtgever, het einde van de opdracht en de verjaring van de stukken. Afdeling 2, de lastgeving, staat in `Lastgeving.lean`.

Open normen ("goed opdrachtnemer", "verantwoorde aanwijzing", "gewichtige redenen", "redelijk loon", "naar redelijkheid", "bijzonder gevaar")
zijn invoer: de regel legt de structuur vast, niet het oordeel.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De zorg, de aanwijzingen en de rekening (art. 7:401 tot en met 7:404) -/

/-- Art. 7:401: de opdrachtnemer neemt bij zijn werkzaamheden de zorg van een goed opdrachtnemer in acht. "Goed" is een open norm; `false` is tekortschieten. -/
@[artikel "7:401"]
def art7_401_zorg (zorgVanGoedOpdrachtnemer : Bool) : Bool := zorgVanGoedOpdrachtnemer

/-- Een aanwijzing van de opdrachtgever over de uitvoering (art. 7:402 lid 1). `verantwoord` is een oordeel en dus invoer. -/
structure Opdrachtaanwijzing where
  tijdig : Bool
  verantwoord : Bool
  deriving DecidableEq, Repr

/-- Art. 7:402 lid 1: de opdrachtnemer is gehouden gevolg te geven aan tijdig verleende en verantwoorde aanwijzingen. -/
@[artikel "7:402" 1]
def Opdrachtaanwijzing.bindend (a : Opdrachtaanwijzing) : Bool := a.tijdig && a.verantwoord

/-- Art. 7:402 lid 2: de opdrachtnemer die op redelijke grond niet bereid is volgens de aanwijzingen te werken, kan opzeggen wegens gewichtige redenen, zo de opdrachtgever hem aan die aanwijzingen houdt. -/
@[artikel "7:402" 2]
def art7_402_lid2_opzegWegensAanwijzing (redelijkeGrond opdrachtgeverHoudtAan : Bool) : Bool := redelijkeGrond && opdrachtgeverHoudtAan

/-- **Een opdrachtnemer die op redelijke grond weigert, kan alleen opzeggen als de opdrachtgever aan de aanwijzing houdt.** -/
theorem art7_402_lid2_voorwaarden : art7_402_lid2_opzegWegensAanwijzing true false = false ∧ art7_402_lid2_opzegWegensAanwijzing false true = false ∧
    art7_402_lid2_opzegWegensAanwijzing true true = true := by decide

/-- **Een aanwijzing die te laat komt of niet verantwoord is, hoeft niet gevolgd te worden.** -/
theorem art7_402_lid1_bindend : (Opdrachtaanwijzing.bindend ⟨true, true⟩) = true ∧ (Opdrachtaanwijzing.bindend ⟨false, true⟩) = false ∧
    (Opdrachtaanwijzing.bindend ⟨true, false⟩) = false := by decide

/-- Art. 7:403 lid 1: de opdrachtnemer houdt de opdrachtgever op de hoogte van zijn werkzaamheden, en stelt hem onverwijld in kennis van de voltooiing als die daarvan onkundig is. Op de hoogte houden en "onverwijld" zijn invoer. -/
@[artikel "7:403" 1]
def art7_403_lid1_informeren (opHoogteGehouden voltooid opdrachtgeverOnkundig onverwijldGemeld : Bool) : Bool :=
  opHoogteGehouden && (!(voltooid && opdrachtgeverOnkundig) || onverwijldGemeld)

/-- Art. 7:403 lid 2: de opdrachtnemer doet verantwoording. Heeft hij gelden ten laste van de opdrachtgever uitgegeven of te diens behoeve ontvangen, dan doet hij daarvan rekening. -/
@[artikel "7:403" 2]
def art7_403_lid2_verantwoording (verantwoordingGedaan geldUitgegevenOfOntvangen rekeningGedaan : Bool) : Bool :=
  verantwoordingGedaan && (!geldUitgegevenOfOntvangen || rekeningGedaan)

/-- **Verantwoording is altijd nodig; rekening alleen als er gelden zijn gegaan.** -/
theorem art7_403_lid2_rekening : art7_403_lid2_verantwoording true false false = true ∧ art7_403_lid2_verantwoording true true false = false ∧
    art7_403_lid2_verantwoording true true true = true ∧ art7_403_lid2_verantwoording false false false = false := by decide

/-- **Een voltooide opdracht moet de opdrachtgever onverwijld gemeld worden als hij het nog niet weet.** Weet hij het al, dan niet. -/
theorem art7_403_lid1_voltooid : art7_403_lid1_informeren true true true false = false ∧ art7_403_lid1_informeren true true true true = true ∧
    art7_403_lid1_informeren true true false false = true ∧ art7_403_lid1_informeren false true true false = false := by decide

/-- Art. 7:404: is de opdracht verleend met het oog op iemand die met de opdrachtnemer, of in zijn dienst, een beroep of bedrijf uitoefent, dan moet die persoon de werkzaamheden zelf verrichten, behoudens wat uit de opdracht volgt over doen door anderen onder zijn verantwoordelijkheid. Het blijft onverminderd de aansprakelijkheid van de opdrachtnemer. -/
@[artikel "7:404"]
def art7_404_zelfVerrichten (metOogOpMedewerkerVanBeroep doorAnderenMag zelfVerricht : Bool) : Bool :=
  !metOogOpMedewerkerVanBeroep || doorAnderenMag || zelfVerricht

/-- **Iemand die de opdracht zelf moet doen, mag die niet zomaar laten doen.** -/
theorem art7_404_zelfdoen : art7_404_zelfVerrichten true false false = false ∧ art7_404_zelfVerrichten true true false = true ∧
    art7_404_zelfVerrichten true false true = true ∧ art7_404_zelfVerrichten false false false = true := by decide

/-- **De persoon die het werk zelf moet doen, neemt de aansprakelijkheid van de opdrachtnemer niet over** ("alles onverminderd de aansprakelijkheid van de
opdrachtnemer"): zijn fout komt voor rekening van het kantoor (art. 6:76). -/
@[artikel "7:404"]
theorem art7_404_aansprakelijk : art7_404_zelfVerrichten true false false = false ∧ ({ schuldHulppersoon := true } : Oorzaak).toerekenbaar = true := by decide

/-! ## Loon en onkosten (art. 7:405 en 7:406) -/

/-- Art. 7:405 lid 1: is de overeenkomst door de opdrachtnemer in de uitoefening van zijn beroep of bedrijf aangegaan, dan is de opdrachtgever hem loon verschuldigd. -/
@[artikel "7:405" 1]
def art7_405_lid1_loonVerschuldigd (opdrachtnemer : Partij) : Bool := opdrachtnemer.inBeroepOfBedrijf

/-- **Een beroepsmatige opdrachtnemer krijgt loon, een vrijwilliger niet (uit lid 1 alleen).** -/
theorem art7_405_lid1_beroep : art7_405_lid1_loonVerschuldigd ⟨true, true⟩ = true ∧ art7_405_lid1_loonVerschuldigd ⟨true, false⟩ = false := by decide

/-- Art. 7:405 lid 2: "indien loon is verschuldigd" en de hoogte niet door partijen is bepaald, dan is het de gebruikelijke berekening, en bij gebreke daarvan een redelijk loon. Is er geen loon verschuldigd (`loonVerschuldigd` false), dan is het loon nul. `bedongen` en `gebruikelijk` zijn in centen (`none`: niet van toepassing); `redelijk` is invoer. -/
@[artikel "7:405" 2]
def art7_405_lid2_loon (loonVerschuldigd : Bool) (bedongen gebruikelijk : Option Nat) (redelijk : Nat) : Nat :=
  if loonVerschuldigd then bedongen.getD (gebruikelijk.getD redelijk) else 0

/-- **Eerst het bedongen loon, dan het gebruikelijke, en pas dan het redelijke. Zonder verschuldigd loon is er niets.** -/
theorem art7_405_lid2_volgorde : art7_405_lid2_loon true (some 5000) (some 4000) 3000 = 5000 ∧ art7_405_lid2_loon true none (some 4000) 3000 = 4000 ∧
    art7_405_lid2_loon true none none 3000 = 3000 ∧ art7_405_lid2_loon false (some 5000) (some 4000) 3000 = 0 := by decide

/-- Art. 7:406 lid 1: de opdrachtgever vergoedt de onkosten verbonden aan de uitvoering, "voor zover deze niet in het loon zijn begrepen". Bedragen in centen; `inLoonBegrepen` is het deel dat in het loon zit. -/
@[artikel "7:406" 1]
def art7_406_lid1_onkosten (onkosten inLoonBegrepen : Nat) : Nat := onkosten - inLoonBegrepen

/-- **Alleen het deel van de onkosten dat niet in het loon zit, wordt apart vergoed.** -/
theorem art7_406_lid1_voorbeeld : art7_406_lid1_onkosten 1200 500 = 700 ∧ art7_406_lid1_onkosten 1200 0 = 1200 ∧ art7_406_lid1_onkosten 1200 1500 = 0 := by decide

/-- Art. 7:406 lid 2: de opdrachtgever vergoedt de schade van de opdrachtnemer door de verwezenlijking van een aan de opdracht verbonden bijzonder gevaar dat hem niet toe te rekenen is. Is de opdrachtnemer in een beroep of bedrijf opgetreden, dan alleen als het gevaar de risico's van dat beroep te buiten gaat. Wordt anderszins tegen loon gewerkt, dan alleen als met het gevaar bij het loon geen rekening is gehouden. -/
@[artikel "7:406" 2]
def art7_406_lid2_gevaar (verwezenlijkt nietToTeRekenen inBeroep buitenBeroepsrisico tegenLoon metGevaarInLoon : Bool) : Bool :=
  verwezenlijkt && nietToTeRekenen && (if inBeroep then buitenBeroepsrisico else !(tegenLoon && metGevaarInLoon))

/-- **Het beroepsrisico is van de beroepsbeoefenaar; een bijzonder gevaar daarbuiten niet. Wie anders dan in beroep tegen loon werkt, krijgt niets als het gevaar in het loon zit.** -/
theorem art7_406_lid2_gevaar_voorbeelden : art7_406_lid2_gevaar true true true false false false = false ∧
    art7_406_lid2_gevaar true true true true false false = true ∧ art7_406_lid2_gevaar true true false false true false = true ∧
    art7_406_lid2_gevaar true true false false true true = false ∧ art7_406_lid2_gevaar true false true false false false = false := by decide

/-! ## Meer opdrachtgevers of opdrachtnemers (art. 7:407) -/

/-- Art. 7:407 lid 1: twee of meer personen die tezamen een opdracht geven, zijn hoofdelijk verbonden tegenover de opdrachtnemer. `none`: geen meerdere opdrachtgevers, dus geen regel. -/
@[artikel "7:407" 1]
def art7_407_lid1_verdeling (aantalOpdrachtgevers : Nat) : Option VerdelingAansprakelijkheid :=
  if 2 ≤ aantalOpdrachtgevers then some .hoofdelijk else none

/-- **Met drie opdrachtgevers kan de opdrachtnemer het hele bedrag van één vorderen, niet een derde.** -/
theorem art7_407_lid1_hoofdelijk : ((art7_407_lid1_verdeling 3).map fun v => v.teVorderen 900 3) = some (900, 1) ∧
    (art7_407_lid1_verdeling 1).isNone = true ∧ (art7_407_lid1_verdeling 2).isSome = true := by decide

/-- Art. 7:407 lid 2: ieder van twee of meer personen die tezamen een opdracht ontvangen, is voor het geheel aansprakelijk voor een tekortkoming in de nakoming, tenzij die hem niet kan worden toegerekend. `oorzaakBijHem` is de oorzaak bij die persoon (Boek 6, art. 6:75–6:77). -/
@[artikel "7:407" 2]
def art7_407_lid2_geheel (aantalOpdrachtnemers : Nat) (tekortkoming : Bool) (oorzaakBijHem : Oorzaak) : Bool :=
  decide (2 ≤ aantalOpdrachtnemers) && tekortkoming && oorzaakBijHem.toerekenbaar

/-- **Van twee opdrachtnemers is ieder voor het geheel aansprakelijk, behalve wie de tekortkoming niet kan worden toegerekend.** -/
theorem art7_407_lid2_overmacht : art7_407_lid2_geheel 2 true {} = false ∧ art7_407_lid2_geheel 2 true { schuld := true } = true ∧
    art7_407_lid2_geheel 2 true { krachtensVerkeersopvatting := true } = true ∧ art7_407_lid2_geheel 1 true { schuld := true } = false ∧
    art7_407_lid2_geheel 2 false { schuld := true } = false := by decide

/-! ## Opzeggen (art. 7:408) -/

/-- Een opdracht en wie haar opzegt (art. 7:408). De opdrachtgever en de opdrachtnemer zijn als `Partij` opgenomen, zodat de begrippen van Boek 6 gelden. -/
@[artikel "7:408" 1, artikel "7:408" 2, artikel "7:408" 3]
structure Opzegging where
  /-- Opzegging door de opdrachtgever (lid 1); anders door de opdrachtnemer. -/
  doorOpdrachtgever : Bool
  opdrachtgever : Partij
  opdrachtnemer : Partij
  /-- De opdracht geldt voor onbepaalde duur (lid 2). -/
  onbepaaldeDuur : Bool := false
  /-- De opdracht eindigt door de volbrenging daarvan (lid 2). -/
  eindigtDoorVolbrenging : Bool := false
  /-- Gewichtige redenen (lid 2). Invoer. -/
  gewichtigeRedenen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:408 lid 1 en 2: mag die opzeggen? De opdrachtgever altijd. De opdrachtnemer die de opdracht in de uitoefening van zijn beroep of bedrijf aanging, alleen wegens gewichtige redenen, of bij onbepaalde duur die niet door volbrenging eindigt. Een opdrachtnemer die niet in beroep werkt, is niet beperkt (lezing; zie README). -/
@[artikel "7:408" 1, artikel "7:408" 2]
def Opzegging.toegestaan (o : Opzegging) : Bool :=
  o.doorOpdrachtgever || !o.opdrachtnemer.inBeroepOfBedrijf || o.gewichtigeRedenen || (o.onbepaaldeDuur && !o.eindigtDoorVolbrenging)

/-- Art. 7:408 lid 3: een natuurlijk persoon die de opdracht niet in de uitoefening van een beroep of bedrijf verstrekte, is "ter zake van een opzegging" geen schadevergoeding verschuldigd (onverminderd art. 7:406). Ook niet als de opdrachtnemer opzegt, bijvoorbeeld omdat de opdrachtgever aan een aanwijzing vasthoudt (art. 7:402 lid 2). -/
@[artikel "7:408" 3]
def Opzegging.geenSchadevergoeding (o : Opzegging) : Bool := o.opdrachtgever.consument

/-- Een opdracht van een beroepsmatige opdrachtnemer aan een opdrachtgever die zelf in beroep handelt, van bepaalde duur die door volbrenging eindigt: het uitgangspunt voor de voorbeelden. -/
def Opzegging.beroepsmatig : Opzegging := { doorOpdrachtgever := false, opdrachtgever := ⟨true, true⟩, opdrachtnemer := ⟨true, true⟩, eindigtDoorVolbrenging := true }

/-- **De opdrachtgever kan altijd opzeggen; de beroepsmatige opdrachtnemer alleen met een reden of bij onbepaalde duur. Wie de opdracht niet in beroep aannam, mag altijd opzeggen.** -/
theorem art7_408_opzeggen : ({ Opzegging.beroepsmatig with doorOpdrachtgever := true }).toegestaan = true ∧ Opzegging.beroepsmatig.toegestaan = false ∧
    ({ Opzegging.beroepsmatig with onbepaaldeDuur := true }).toegestaan = false ∧
    ({ Opzegging.beroepsmatig with onbepaaldeDuur := true, eindigtDoorVolbrenging := false }).toegestaan = true ∧
    ({ Opzegging.beroepsmatig with gewichtigeRedenen := true }).toegestaan = true ∧
    ({ Opzegging.beroepsmatig with opdrachtnemer := ⟨true, false⟩ }).toegestaan = true ∧
    Opzegging.beroepsmatig.opdrachtgever = ⟨true, true⟩ ∧ Opzegging.beroepsmatig.opdrachtnemer = ⟨true, true⟩ := by decide

/-- **Een gewichtige reden uit art. 7:402 lid 2 maakt de opzegging mogelijk, ook bij een opdracht van bepaalde duur.** -/
theorem art7_402_lid2_via_408 : ({ Opzegging.beroepsmatig with gewichtigeRedenen := art7_402_lid2_opzegWegensAanwijzing true true }).toegestaan = true := by decide

/-- **Een consument betaalt wegens een opzegging geen schadevergoeding, wie er ook opzegt.** Een bedrijf heeft die bescherming niet. -/
theorem art7_408_lid3_consument : ({ Opzegging.beroepsmatig with doorOpdrachtgever := true, opdrachtgever := ⟨true, false⟩ }).geenSchadevergoeding = true ∧
    ({ Opzegging.beroepsmatig with doorOpdrachtgever := true, opdrachtgever := ⟨true, true⟩ }).geenSchadevergoeding = false ∧
    ({ Opzegging.beroepsmatig with opdrachtgever := ⟨true, false⟩ }).geenSchadevergoeding = true := by decide

/-! ## Het einde door de dood (art. 7:409 en 7:410) -/

/-- Art. 7:409 lid 1: een opdracht die met het oog op een bepaalde persoon is verleend, eindigt door zijn dood. -/
@[artikel "7:409" 1]
def art7_409_lid1_eindigtDoorDood (metOogOpDiePersoon doodVanDiePersoon : Bool) : Bool := metOogOpDiePersoon && doodVanDiePersoon

/-- Op wie na de dood van de opdrachtnemer de zorg voor de wederpartij rust (art. 7:409 lid 2, en 7:422 lid 4 voor de lasthebber). -/
@[artikel "7:409" 2, artikel "7:422" 4]
inductive Nazorgplichtige where
  /-- Een erfgenaam, "indien zij kennis dragen van de erfopvolging en van de opdracht". -/
  | erfgenaam (kentErfopvolging kentOpdracht : Bool)
  /-- "degenen in wier dienst of met wie de opdrachtnemer een beroep of bedrijf uitoefende": zijn werkgever of zijn vakgenoten, niet zijn personeel. -/
  | werkgeverOfVakgenoot
  deriving DecidableEq, Repr

/-- Art. 7:409 lid 2: moet deze persoon al datgene doen wat de omstandigheden in het belang van de wederpartij eisen? Alleen als de opdracht door de dood eindigde. Lezing: de werkgever of vakgenoot hoeft geen kennis te hebben (zie README). -/
@[artikel "7:409" 2]
def Nazorgplichtige.moet (eindigtDoorDood : Bool) : Nazorgplichtige → Bool
  | .erfgenaam kentErfopvolging kentOpdracht => eindigtDoorDood && kentErfopvolging && kentOpdracht
  | .werkgeverOfVakgenoot => eindigtDoorDood

/-- **Een opdracht met het oog op een bepaalde persoon eindigt alleen door diens dood.** -/
theorem art7_409_lid1_eindigt : art7_409_lid1_eindigtDoorDood true false = false ∧ art7_409_lid1_eindigtDoorDood true true = true ∧
    art7_409_lid1_eindigtDoorDood false true = false := by decide

/-- **Sterft een advocaat in loondienst, dan moet zijn kantoor de zaak waarnemen, en een erfgenaam alleen als die van de erfenis en van de opdracht weet.** Eindigt de opdracht niet door de dood, dan geldt de plicht niet. -/
theorem art7_409_lid2_plicht (d e k : Bool) : (Nazorgplichtige.erfgenaam e k).moet d = (d && e && k) ∧ Nazorgplichtige.werkgeverOfVakgenoot.moet d = d ∧
    Nazorgplichtige.werkgeverOfVakgenoot.moet (art7_409_lid1_eindigtDoorDood false true) = false := ⟨rfl, rfl, by decide⟩

/-- Art. 7:410 lid 1: de dood van de opdrachtgever doet de opdracht alleen eindigen als dat uit de overeenkomst voortvloeit, en dan pas vanaf het tijdstip waarop de opdrachtnemer de dood heeft gekend. `none`: de opdracht eindigt (nog) niet. -/
@[artikel "7:410" 1]
def art7_410_lid1_eindigtVanaf (doodOpdrachtgever uitDeOvereenkomst : Bool) (opdrachtnemerKentDoodOp : Option Dag) : Option Dag :=
  if doodOpdrachtgever && uitDeOvereenkomst then opdrachtnemerKentDoodOp else none

/-- Art. 7:410 lid 2: eindigt de opdracht door de dood van de opdrachtgever, dan is de opdrachtnemer niettemin verplicht al datgene te doen wat de omstandigheden in het belang van de wederpartij eisen. Art. 7:422 lid 3 legt dezelfde plicht bij de lasthebber. -/
@[artikel "7:410" 2]
def art7_410_lid2_plicht (eindigtVanaf : Option Dag) : Bool := eindigtVanaf.isSome

/-- **De dood van de opdrachtgever beëindigt de opdracht alleen als dat uit de overeenkomst volgt; zo niet, dan geldt de nazorgplicht ook niet.** -/
theorem art7_410_eindigt : art7_410_lid1_eindigtVanaf true true (some 100) = some 100 ∧ art7_410_lid1_eindigtVanaf true false (some 100) = none ∧
    art7_410_lid1_eindigtVanaf true true none = none ∧ art7_410_lid2_plicht (art7_410_lid1_eindigtVanaf true true (some 100)) = true ∧
    art7_410_lid2_plicht (art7_410_lid1_eindigtVanaf true false (some 100)) = false := by decide

/-! ## Einde voor de volbrenging en de rekening (art. 7:411) -/

/-- Art. 7:411 lid 1: heeft de opdrachtnemer recht op een deel van het loon? Ja, als de overeenkomst eindigt voordat de opdracht is volbracht of de tijd is verstreken (`eindigtVoortijdig`), en het loon van die volbrenging of dat verstrijken afhangt (`loonHangtDaarvanAf`). -/
@[artikel "7:411" 1]
def art7_411_lid1_recht (eindigtVoortijdig loonHangtDaarvanAf : Bool) : Bool := eindigtVoortijdig && loonHangtDaarvanAf

/-- Art. 7:411 lid 2: het volle loon is er alleen als het einde aan de opdrachtgever toe te rekenen is, en de betaling van het volle loon, gelet op alle omstandigheden, redelijk is. -/
@[artikel "7:411" 2]
def art7_411_lid2_volleLoon (eindeToerekenbaarAanOpdrachtgever volleLoonRedelijk : Bool) : Bool :=
  eindeToerekenbaarAanOpdrachtgever && volleLoonRedelijk

/-- Art. 7:411 lid 1 en 2: het loon na een voortijdig einde, in centen; `none`: het artikel is niet van toepassing. `redelijkDeel` is het oordeel naar redelijkheid, waarbij "onder meer" tellen de verrichte werkzaamheden, het voordeel van de opdrachtgever en de grond van het einde; het is een deel van het loon en dus nooit meer dan dat. Van het volle loon gaan de besparingen af. Lezing: die aftrek geldt alleen voor het volle loon (zie README). -/
@[artikel "7:411" 1, artikel "7:411" 2]
def art7_411_loon (recht volleLoon : Bool) (loon besparingen redelijkDeel : Nat) : Option Nat :=
  if recht then some (if volleLoon then loon - besparingen else min redelijkDeel loon) else none

/-- **Het volle loon is er alleen als het einde aan de opdrachtgever te wijten is én het redelijk is, en dan gaan de besparingen eraf.** Anders blijft een redelijk deel, nooit meer dan het loon zelf. -/
theorem art7_411_bedrag (t r : Bool) : art7_411_loon (art7_411_lid1_recht true true) (art7_411_lid2_volleLoon true true) 10000 3000 2000 = some 7000 ∧
    art7_411_loon (art7_411_lid1_recht true true) (art7_411_lid2_volleLoon false r) 10000 3000 2000 = some 2000 ∧
    art7_411_loon (art7_411_lid1_recht true true) (art7_411_lid2_volleLoon t false) 10000 3000 12000 = some 10000 ∧
    art7_411_loon (art7_411_lid1_recht true false) t 10000 3000 2000 = none ∧ art7_411_loon (art7_411_lid1_recht false true) t 10000 3000 2000 = none := by
  cases t <;> cases r <;> decide

/-! ## Verjaring van de stukken (art. 7:412) -/

/-- Art. 7:412: de vordering tot afgifte van de stukken die de opdrachtnemer ter zake van de opdracht onder zich heeft, verjaart vijf jaar na de dag volgende op die waarop zijn bemoeiingen zijn geëindigd. De dag van het einde telt dus niet mee, zoals gewoonlijk bij `Verjaringstermijn` in Boek 3. -/
@[artikel "7:412"]
def art7_412_termijn (bemoeiingenEindigden : Dag) : Verjaringstermijn := { feit := bemoeiingenEindigden, jaren := 5 }

/-- Art. 7:412: is de vordering tot afgifte op dag `op` verjaard? -/
@[artikel "7:412"]
def art7_412_verjaard (bemoeiingenEindigden op : Dag) : Bool := isVerjaard (some (art7_412_termijn bemoeiingenEindigden).laatsteDag) op

/-- **Eindigden de bemoeiingen op 1 maart 2026, dan kan de afgifte tot en met 1 maart 2031 worden gevorderd, en niet meer de dag erna.** -/
theorem art7_412_vijfJaar : let eind := Datum.nr ⟨2026, 3, 1⟩; (art7_412_termijn eind).laatsteDag = Datum.nr ⟨2031, 3, 1⟩ ∧
    art7_412_verjaard eind (Datum.nr ⟨2031, 3, 1⟩) = false ∧ art7_412_verjaard eind (Datum.nr ⟨2031, 3, 2⟩) = true := by decide +kernel

/-! ## Dwingend recht (art. 7:413) -/

/-- Art. 7:413 lid 1: van art. 7:408 lid 3 kan niet worden afgeweken. Het gevolg staat in art. 3:40 lid 2: de bepaling beschermt alleen de opdrachtgever die niet in beroep of bedrijf handelt, dus een beding ertegen is vernietigbaar (lezing, zie README). -/
@[artikel "7:413" 1]
def art7_413_lid1_geenAfwijking (afwijkt : Bool) : Geldigheid := halfdwingend afwijkt false

/-- Art. 7:413 lid 2: van art. 7:408 lid 1 en art. 7:411 kan niet ten nadele van een natuurlijk persoon-opdrachtgever als bedoeld in art. 7:408 lid 3 worden afgeweken. Dat is `halfdwingend`: een afwijking die hem benadeelt, is vernietigbaar (art. 3:40 lid 2). -/
@[artikel "7:413" 2]
def art7_413_lid2_afwijking (opdrachtgeverConsument afwijkingTenNadeel : Bool) : Geldigheid :=
  halfdwingend (opdrachtgeverConsument && afwijkingTenNadeel) false

/-- Art. 7:413 lid 3: van art. 7:412 kan "slechts op dezelfde voet" worden afgeweken als van de verjaringsregels van titel 11 van Boek 3. `magVolgensTitel11`: van die regels zou zo mogen worden afgeweken. -/
@[artikel "7:413" 3]
def art7_413_lid3_verjaring (afwijkt magVolgensTitel11 : Bool) : Bool := !afwijkt || magVolgensTitel11

/-- **Wie vooraf belooft zich niet op de verjaring van 7:412 te beroepen, zit daar niet aan vast**: titel 11 laat afstand pas toe als de verjaring is voltooid (art. 3:322 lid 3). -/
theorem art7_413_lid3_afstandVooraf (eind afstand op : Dag) (h : art7_412_verjaard eind op = true) (ha : afstand ≤ (art7_412_termijn eind).laatsteDag) :
    art3_322_afgewezen (art7_412_verjaard eind op) true (some afstand) ((art7_412_termijn eind).laatsteDag + 1) = true ∧
    art7_413_lid3_verjaring true (decide ((art7_412_termijn eind).laatsteDag < afstand)) = false := by
  refine ⟨by rw [h]; exact art3_322_vooraf _ _ (Nat.lt_succ_of_le ha), ?_⟩
  simp [art7_413_lid3_verjaring, Nat.not_lt.mpr ha]

/-- **Van de consumentenbescherming in 7:408 lid 3 valt niet af te wijken, en wat de consument benadeelt is vernietigbaar.** -/
theorem art7_413_dwingend : art7_413_lid1_geenAfwijking true = .vernietigbaar ∧ art7_413_lid1_geenAfwijking false = .geldig ∧
    art7_413_lid2_afwijking true true = .vernietigbaar ∧ art7_413_lid2_afwijking false true = .geldig ∧
    art7_413_lid2_afwijking true false = .geldig ∧ art7_413_lid3_verjaring true false = false ∧
    art7_413_lid3_verjaring true true = true ∧ art7_413_lid3_verjaring false false = true := by decide

/-! ## Afwijken van de afdeling (art. 7:400 lid 2) -/

/-- Waaruit volgt dat voor één bepaling van art. 7:401 tot en met 7:412 iets anders geldt (art. 7:400 lid 2): de wet, de inhoud of aard van de opdracht, een andere rechtshandeling of de gewoonte. -/
@[artikel "7:400" 2]
structure Opzijzetting where
  wet : Bool := false
  inhoudOfAard : Bool := false
  andereRechtshandeling : Bool := false
  gewoonte : Bool := false
  deriving DecidableEq, Repr

/-- De bepalingen van de afdeling, naar de ruimte die art. 7:413 laat. -/
@[artikel "7:413" 1, artikel "7:413" 2, artikel "7:413" 3]
inductive Opdrachtbepaling where
  /-- Art. 7:408 lid 3 (lid 1). -/
  | geenSchadevergoeding
  /-- Art. 7:408 lid 1 of art. 7:411 (lid 2). -/
  | opzeggenOfLoonBijEinde
  /-- Art. 7:412 (lid 3). -/
  | verjaringStukken
  /-- Elke andere bepaling: vrij volgens art. 7:413. Bij lastgeving en agentuur is meer dwingend (art. 7:422 lid 2 en 7:445 lid 1). -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 7:413: mogen partijen van deze bepaling afwijken? -/
@[artikel "7:413" 1, artikel "7:413" 2, artikel "7:413" 3]
def Opdrachtbepaling.afwijkenMag (opdrachtgeverConsument tenNadele magVolgensTitel11 : Bool) : Opdrachtbepaling → Bool
  | .geenSchadevergoeding => art7_413_lid1_geenAfwijking true == .geldig
  | .opzeggenOfLoonBijEinde => art7_413_lid2_afwijking opdrachtgeverConsument tenNadele == .geldig
  | .verjaringStukken => art7_413_lid3_verjaring true magVolgensTitel11
  | .andere => true

/-- Art. 7:400 lid 2: geldt deze bepaling? "tenzij iets anders voortvloeit" uit een van de bronnen van `Opzijzetting`, en dat "onverminderd artikel 413": alleen de wet gaat ook voor waar partijen niet mogen afwijken. Elke bepaling wordt apart bekeken; een afspraak over het loon raakt de zorgplicht niet. -/
@[artikel "7:400" 2]
def Opzijzetting.bepalingGeldt (o : Opzijzetting) (afwijkenMag : Bool) : Bool :=
  !(o.wet || ((o.inhoudOfAard || o.andereRechtshandeling || o.gewoonte) && afwijkenMag))

/-- **Een afspraak, de aard van de opdracht of een gewoonte zet een gewone bepaling opzij, maar niet het recht van een consument om zonder schadevergoeding op te zeggen.** Een andere wet kan dat wel. -/
theorem art7_400_lid2_bronnen (c n t : Bool) : let vrij := Opdrachtbepaling.andere.afwijkenMag c n t; let vast := Opdrachtbepaling.geenSchadevergoeding.afwijkenMag c n t
    Opzijzetting.bepalingGeldt {} vrij = true ∧ Opzijzetting.bepalingGeldt { gewoonte := true } vrij = false ∧
    Opzijzetting.bepalingGeldt { inhoudOfAard := true } vrij = false ∧ Opzijzetting.bepalingGeldt { andereRechtshandeling := true } vrij = false ∧
    Opzijzetting.bepalingGeldt { gewoonte := true, inhoudOfAard := true, andereRechtshandeling := true } vast = true ∧ Opzijzetting.bepalingGeldt { wet := true } vast = false ∧
    Opzijzetting.bepalingGeldt { andereRechtshandeling := true } (Opdrachtbepaling.opzeggenOfLoonBijEinde.afwijkenMag c n t) = (c && n) ∧
    Opzijzetting.bepalingGeldt { andereRechtshandeling := true } (Opdrachtbepaling.verjaringStukken.afwijkenMag c n t) = !t := by
  cases c <;> cases n <;> cases t <;> decide

end Wetgeving.BurgerlijkWetboek
