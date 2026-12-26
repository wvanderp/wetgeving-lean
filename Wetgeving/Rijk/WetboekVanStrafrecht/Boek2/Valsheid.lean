import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Strafbepaling

/-!
# Wetboek van Strafrecht, Boek 2, titel X–XIII: valsheid en burgerlijke staat (art. 208–238)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

Art. 211, 212 en 233 staan niet (meer) in de tekst.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Titel X: munten en bankbiljetten -/

/-- Art. 208: geld namaken of vervalsen. -/
@[artikel "208"]
def art208 : Strafbepaling := strafbaar sr!"208" 0 (gevangenisOfBoete (jaar 9) .vijfde)
/-- Art. 209: vals geld uitgeven of daarvoor in handen hebben. -/
@[artikel "209"]
def art209 : Strafbepaling := strafbaar sr!"209" 0 (gevangenisOfBoete (jaar 9) .vijfde)
/-- Art. 210: echt geld voortijdig in omloop brengen. -/
@[artikel "210"]
def art210 : Strafbepaling := strafbaar sr!"210" 0 (gevangenisOfBoete (jaar 5) .vijfde)
/-- Art. 213: opzettelijk vals geld uitgeven, buiten art. 209. -/
@[artikel "213"]
def art213 : Strafbepaling := strafbaar sr!"213" 0 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 214: middelen om geld na te maken vervaardigen of voorhanden hebben. -/
@[artikel "214"]
def art214 : Strafbepaling := strafbaar sr!"214" 0 (gevangenisOfBoete (jaar 4) .vierde)

/-- Wat iemand met munten of biljetten doet. -/
@[artikel "208", artikel "209", artikel "210", artikel "213", artikel "214"]
inductive Geldfeit where
  /-- Art. 208: namaken of vervalsen. -/
  | namaken (oogmerkUitgeven : Bool)
  /-- Vals geld uitgeven. Zelf gemaakt, of vals ontvangen terwijl men dat wist: art. 209; anders art. 213. -/
  | uitgeven (opzet zelfGemaakt wistBijOntvangst : Bool)
  /-- Art. 209: vals geld ontvangen, zich verschaffen, in voorraad hebben, vervoeren of in-, door- of uitvoeren. -/
  | voorradig (oogmerkUitgeven zelfGemaakt wistBijOntvangst : Bool)
  /-- Art. 210: geld dat nog in omloop gebracht moet worden, wederrechtelijk in omloop brengen of daarvoor hebben. -/
  | voortijdigInOmloop (opzettelijkEnWederrechtelijk : Bool)
  /-- Art. 214: stoffen, voorwerpen of gegevens om geld na te maken. -/
  | middelen (weetBestemming : Bool)
  deriving DecidableEq, Repr

/-- Art. 208–214: welke bepaling geldt? -/
@[artikel "208", artikel "209", artikel "210", artikel "213", artikel "214"]
def Geldfeit.toepasselijk : Geldfeit → Option Strafbepaling
  | .namaken o => art208.als o
  | .uitgeven o z w => (if z || w then art209 else art213).als o
  | .voorradig o z w => art209.als (o && (z || w))
  | .voortijdigInOmloop o => art210.als o
  | .middelen w => art214.als w

/-- **Wie vals geld te goeder trouw ontving, betaalt er lichter mee.** Vier jaar in plaats van negen. -/
theorem valsGeld_goedeTrouw : (Geldfeit.uitgeven true false false).toepasselijk = some art213 ∧
    (Geldfeit.uitgeven true false true).toepasselijk = some art209 ∧ art213.gevangenis < art209.gevangenis := by decide

/-- Art. 214bis: vals geld en middelen die uit hun aard voor vervalsing zijn bestemd, worden verbeurd verklaard, van wie ze ook
zijn. De rechter heeft geen keuze; art. 33a over de eigenaar geldt hier niet. -/
@[artikel "214bis"]
def art214bis_verbeurd (veroordeeldUitTitelX valsGeldOfVervalsingsmiddel gebruiktOfVoorwerpVanMisdrijf : Bool)
    (_vanWie : Eigenaar) : Bool :=
  veroordeeldUitTitelX && valsGeldOfVervalsingsmiddel && gebruiktOfVoorwerpVanMisdrijf

/-- Art. 215: ontzetting bij art. 208 tot en met 210. -/
@[artikel "215"]
def art215_bijkomend (a : Artikelnr) : Bijkomend := if srs!"208 t/m 210".bevat a then { rechten := rechten1_2_4 } else {}

/-- De strafbepalingen van titel X. -/
def titelX : List Strafbepaling := [art208, art209, art210, art213, art214]

/-! ## Titel XI: zegels en merken -/

/-- Art. 216 lid 1: zegels van het Rijk namaken of vervalsen, of met echte stempels wederrechtelijk maken. -/
@[artikel "216" 1]
def art216 : Strafbepaling := strafbaar sr!"216" 1 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 217: valse merken op edelmetaal. -/
@[artikel "217"]
def art217 : Strafbepaling := strafbaar sr!"217" 0 (gevangenisOfBoete (jaar 5) .vijfde)
/-- Art. 218: valse metrologische merken. -/
@[artikel "218"]
def art218 : Strafbepaling := strafbaar sr!"218" 0 (gevangenisOfBoete (jaar 3) .vijfde)
/-- Art. 219: valse andere wettelijke merken op goederen of verpakking. -/
@[artikel "219"]
def art219 : Strafbepaling := strafbaar sr!"219" 0 (gevangenisOfBoete (jaar 2) .vijfde)

/-- Waarop de valsheid ziet (art. 216–219). -/
@[artikel "216", artikel "217", artikel "218", artikel "219"]
inductive ZegelOfMerk where
  /-- Art. 216 lid 1: van rijkswege uitgegeven. -/
  | rijkszegel
  /-- Art. 216 lid 2: postzegels met "Nederland" en zegels van het Rijn- en binnenvaartafvalverdrag. -/
  | postOfAfvalzegel
  /-- Art. 217: palladium, platina, goud of zilver. -/
  | edelmetaal
  | metrologisch
  /-- Art. 219: een ander merk dat krachtens wettelijk voorschrift wordt geplaatst. -/
  | anderWettelijk
  deriving DecidableEq, Repr

/-- De strafbepaling bij het zegel of merk. -/
@[artikel "216" 1, artikel "216" 2, artikel "217", artikel "218", artikel "219"]
def ZegelOfMerk.bepaling : ZegelOfMerk → Strafbepaling
  | .rijkszegel | .postOfAfvalzegel => art216
  | .edelmetaal => art217
  | .metrologisch => art218
  | .anderWettelijk => art219

/-- Hoe het zegel of merk vals is. -/
@[artikel "216" 1, artikel "217", artikel "218", artikel "219"]
inductive Vervalsingswijze where
  /-- 1°: namaken, vals plaatsen of een echt merk vervalsen. -/
  | valsOfVervalst
  /-- 2°: met wederrechtelijk gebruik van echte stempels of apparatuur. -/
  | echteStempelWederrechtelijk
  /-- 3°: een echt merk overzetten (art. 217) of gebruiken voor goederen waarvoor het niet is bestemd (art. 219). -/
  | echtMerkElders
  deriving DecidableEq, Repr

/-- Art. 216–219: het oogmerk is steeds het zegel of voorwerp als echt te (laten) gebruiken. Een echt merk elders gebruiken is
alleen bij edelmetaal en andere wettelijke merken genoemd. -/
@[artikel "216" 1, artikel "217", artikel "218", artikel "219"]
def zegel_toepasselijk (m : ZegelOfMerk) (w : Vervalsingswijze) (oogmerkAlsEchtGebruiken : Bool) : Option Strafbepaling :=
  m.bepaling.als (oogmerkAlsEchtGebruiken && (w != .echtMerkElders || m == .edelmetaal || m == .anderWettelijk))

/-- **Een ijkmerk overzetten staat niet in de wet.** Een echt keurmerk van goud op ander metaal zetten is strafbaar, en een echt
handelsmerk op verkeerde waar ook; een echt metrologisch merk op een ander meetinstrument noemt art. 218 niet. -/
theorem art218_overzetten : zegel_toepasselijk .metrologisch .echtMerkElders true = none ∧
    zegel_toepasselijk .edelmetaal .echtMerkElders true = some art217 ∧
    zegel_toepasselijk .anderWettelijk .echtMerkElders true = some art219 := by decide

/-- Art. 220: valse zegels, tekens of merken gebruiken, verkopen of invoeren: dezelfde straf als op de vervalsing. -/
@[artikel "220"]
def art220_toepasselijk (m : ZegelOfMerk) (opzet valsOfWederrechtelijk gebruiktVerkochtOfIngevoerd : Bool) : Option Strafbepaling :=
  (strafbaar sr!"220" 0 m.bepaling.straf).als (opzet && valsOfWederrechtelijk && gebruiktVerkochtOfIngevoerd)

/-- Art. 221 lid 1: een afkeuringsmerk weghalen. -/
@[artikel "221" 1]
def art221_lid1 : Strafbepaling := strafbaar sr!"221" 1 (gevangenisOfBoete (jaar 1) .vierde)
/-- Art. 221 lid 2: zulke voorwerpen gebruiken of verkopen. -/
@[artikel "221" 2]
def art221_lid2 : Strafbepaling := strafbaar sr!"221" 2 art221_lid1.straf
/-- Art. 222 lid 1: gebruikte zegels opnieuw bruikbaar maken. -/
@[artikel "222" 1]
def art222_lid1 : Strafbepaling := strafbaar sr!"222" 1 (gevangenisOfBoete (jaar 3) .vijfde)
/-- Art. 222 lid 2: zulke zegels gebruiken, verkopen of invoeren. -/
@[artikel "222" 2]
def art222_lid2 : Strafbepaling := strafbaar sr!"222" 2 art222_lid1.straf

/-- Art. 221 en 222: een merk weghalen dat hergebruik moet beletten, of wat daarvan is ontdaan opzettelijk gebruiken. -/
@[artikel "221" 1, artikel "221" 2, artikel "222" 1, artikel "222" 2]
def art221_222_toepasselijk (gebruiktZegel ontdaanMetOogmerk opzettelijkGebruiktOfVerkocht : Bool) : Option Strafbepaling :=
  if gebruiktZegel then art222_lid1.als ontdaanMetOogmerk <|> art222_lid2.als opzettelijkGebruiktOfVerkocht
  else art221_lid1.als ontdaanMetOogmerk <|> art221_lid2.als opzettelijkGebruiktOfVerkocht

/-- Art. 222bis: art. 216, 219, 220 en 222 gelden ook voor zegels en merken van Aruba, Curaçao, Sint Maarten, andere staten en
volkenrechtelijke organisaties. -/
@[artikel "222bis"]
def art222bis_ookBuitenlands (a : Artikelnr) : Bool := srs!"216, 219, 220, 222".bevat a

/-- **Een vals buitenlands goudmerk is alleen als "ander merk" te vervolgen.** Art. 222bis slaat art. 217 en 218 over. -/
theorem art222bis_zonderEdelmetaal : art222bis_ookBuitenlands art217.plaats.artikel = false ∧
    art222bis_ookBuitenlands art218.plaats.artikel = false ∧ art222bis_ookBuitenlands art219.plaats.artikel = true := by decide

/-- Art. 223: middelen voor het vervalsen van zegels voorhanden hebben. -/
@[artikel "223"]
def art223 : Strafbepaling := strafbaar sr!"223" 0 (gevangenisOfBoete (maand 6) .vierde)
/-- Art. 223: hij weet van de bestemming voor art. 216, ook in verband met art. 222bis. -/
@[artikel "223"]
def art223_vervuld (voorhanden weetBestemmingVoorArt216 : Bool) : Bool := voorhanden && weetBestemmingVoorArt216

/-- **Stempels voor vals geld wegen acht keer zo zwaar als stempels voor valse zegels.** Vier jaar tegen zes maanden, terwijl de
vervalsing zelf anderhalf keer zoveel oplevert. -/
theorem art223_licht : art214.gevangenis = 8 * art223.gevangenis ∧ 2 * art208.gevangenis = 3 * art216.gevangenis := by decide

/-- Art. 224: ontzetting bij art. 216 tot en met 222bis. -/
@[artikel "224"]
def art224_bijkomend (a : Artikelnr) : Bijkomend := if srs!"216 t/m 222bis".bevat a then { rechten := rechten1_2_4 } else {}

/-- De strafbepalingen van titel XI. Art. 220 neemt de straffen van art. 216–219 over. -/
def titelXI : List Strafbepaling :=
  [art216, art217, art218, art219, art221_lid1, art221_lid2, art222_lid1, art222_lid2, art223]

/-! ## Titel XII: geschriften, gegevens en biometrie -/

/-- Art. 225 lid 1: valsheid in geschrift. -/
@[artikel "225" 1]
def art225_lid1 : Strafbepaling := strafbaar sr!"225" 1 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 225 lid 2: een vals geschrift gebruiken, afleveren of voorhanden hebben. -/
@[artikel "225" 2]
def art225_lid2 : Strafbepaling := strafbaar sr!"225" 2 art225_lid1.straf
/-- Art. 225 lid 3: met het oogmerk een terroristisch misdrijf voor te bereiden: een derde hoger. -/
@[artikel "225" 3]
def art225_lid3 : Strafbepaling := strafbaar sr!"225" 3 art225_lid1.straf.terroristischVoorbereidend
/-- Art. 226 lid 1: valsheid in bijzonder vertrouwde stukken. -/
@[artikel "226" 1]
def art226_lid1 : Strafbepaling := strafbaar sr!"226" 1 (gevangenisOfBoete (jaar 7) .vijfde)
/-- Art. 226 lid 2: zulke stukken gebruiken, voorhanden hebben of verhandelen. -/
@[artikel "226" 2]
def art226_lid2 : Strafbepaling := strafbaar sr!"226" 2 art226_lid1.straf

/-- Het soort geschrift. -/
@[artikel "225" 1, artikel "226" 1]
inductive Geschrift where
  /-- Art. 225: bestemd om tot bewijs van enig feit te dienen. -/
  | bewijsbestemming
  /-- Art. 226 lid 1 onder 1°. -/ | authentiekeAkte
  /-- 2°: van een staat, provincie, gemeente of openbare instelling. -/ | overheidsschuldbrief
  /-- 3°: van een vereniging, stichting of vennootschap. -/ | aandeelOfSchuldbrief
  /-- 4°: talons, dividend- of rentebewijzen bij 2° en 3°. -/ | dividendOfRentebewijs
  /-- 5° -/ | kredietOfHandelspapier
  /-- Zonder bewijsbestemming: buiten deze artikelen. -/ | overig
  deriving DecidableEq, Repr

/-- Wat iemand met het geschrift doet. -/
@[artikel "225" 1, artikel "225" 2, artikel "226" 2]
inductive Geschrifthandeling where
  /-- Vals opmaken of vervalsen, met het oogmerk het als echt te (laten) gebruiken. -/
  | vervalsen (oogmerkAlsEcht : Bool)
  | gebruiken (opzet : Bool)
  /-- Afleveren of voorhanden hebben, terwijl hij weet of moet vermoeden dat het voor zulk gebruik is bestemd. -/
  | afleverenOfVoorhanden (opzet weetOfMoetVermoeden : Bool)
  /-- Alleen art. 226: ontvangen, zich verschaffen, vervoeren, verkopen of overdragen. -/
  | verhandelen (opzet weetOfMoetVermoeden : Bool)
  deriving DecidableEq, Repr

/-- Art. 225 en 226: welke bepaling geldt? -/
@[artikel "225" 1, artikel "225" 2, artikel "225" 3, artikel "226" 1, artikel "226" 2]
def valsheid_toepasselijk (g : Geschrift) (h : Geschrifthandeling) (oogmerkTerroristischVoorbereiden : Bool := false) :
    Option Strafbepaling :=
  match g with
  | .overig => none
  | .bewijsbestemming =>
    (match h with
      | .vervalsen o => art225_lid1.als o
      | .gebruiken o => art225_lid2.als o
      | .afleverenOfVoorhanden o w => art225_lid2.als (o && w)
      | .verhandelen .. => none).map fun b => if oogmerkTerroristischVoorbereiden then art225_lid3 else b
  | _ => match h with
    | .vervalsen o => art226_lid1.als o
    | .gebruiken o => art226_lid2.als o
    | .afleverenOfVoorhanden o w | .verhandelen o w => art226_lid2.als (o && w)

/-- **Voor een aanslag een authentieke akte vervalsen is lichter dan een gewoon geschrift.** De verhoging van art. 225 lid 3
geldt alleen voor art. 225 zelf: acht jaar. Art. 226 blijft op zeven. Een officier die voor art. 225 kiest, omzeilt dat. -/
theorem art226_zonderVerhoging :
    (valsheid_toepasselijk .bewijsbestemming (.vervalsen true) true).map (·.gevangenis) = some (jaar 8) ∧
    (valsheid_toepasselijk .authentiekeAkte (.vervalsen true) true).map (·.gevangenis) = some (jaar 7) := by decide

/-- Art. 227 lid 1: een valse opgave in een authentieke akte laten opnemen. -/
@[artikel "227" 1]
def art227_lid1 : Strafbepaling := strafbaar sr!"227" 1 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 227 lid 2: zo'n akte gebruiken, afleveren of voorhanden hebben. -/
@[artikel "227" 2]
def art227_lid2 : Strafbepaling := strafbaar sr!"227" 2 art227_lid1.straf
/-- Art. 227: welk lid geldt? -/
@[artikel "227" 1, artikel "227" 2]
def art227_toepasselijk (valseOpgaveOpgenomen oogmerkGebruikAlsWaar opzettelijkGebruikt voorhandenMetWetenschap : Bool) :
    Option Strafbepaling :=
  art227_lid1.als (valseOpgaveOpgenomen && oogmerkGebruikAlsWaar) <|>
    art227_lid2.als (opzettelijkGebruikt || voorhandenMetWetenschap)

/-- Art. 227a: onware gegevens verstrekken voor een uitkering of tegemoetkoming. -/
@[artikel "227a"]
def art227a : Strafbepaling := strafbaar sr!"227a" 0 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 227b: gegevens daarvoor verzwijgen. -/
@[artikel "227b"]
def art227b : Strafbepaling := strafbaar sr!"227b" 0 (gevangenisOfBoete (jaar 4) .vijfde)

/-- Feiten rond een verstrekking of tegemoetkoming; art. 447c en 447d gebruiken ze ook. -/
@[artikel "227a", artikel "227b"]
structure Uitkeringsfeit where
  opzet : Bool
  onwareGegevensVerstrekt : Bool := false
  /-- In strijd met een wettelijke plicht niet tijdig gegevens verstrekt. -/
  gegevensVerzwegen : Bool := false
  /-- Het feit bestaat uit valsheid in geschrift; dan geldt art. 225. -/
  doorValsheidInGeschrift : Bool := false
  /-- Het feit kan strekken tot bevoordeling van zichzelf of een ander. -/
  kanBevoordelen : Bool := true
  /-- Hij weet of moet vermoeden dat de gegevens van belang zijn voor recht, hoogte of duur. -/
  weetOfMoetVermoedenBelang : Bool := true
  deriving DecidableEq, Repr

/-- Art. 227a en 227b: welk artikel geldt? -/
@[artikel "227a", artikel "227b"]
def Uitkeringsfeit.toepasselijk (f : Uitkeringsfeit) : Option Strafbepaling :=
  let gemeen := f.opzet && f.kanBevoordelen && f.weetOfMoetVermoedenBelang
  art227a.als (gemeen && f.onwareGegevensVerstrekt && !f.doorValsheidInGeschrift) <|> art227b.als (gemeen && f.gegevensVerzwegen)

/-- Art. 227c lid 1: door onware of verzwegen gegevens geld uit de begroting van de Europese Unie wederrechtelijk laten ontvangen of
achterhouden. -/
@[artikel "227c" 1]
def art227c_lid1 : Strafbepaling := strafbaar sr!"227c" 1 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 227c lid 2: de middelen van die begroting daardoor verminderen. -/
@[artikel "227c" 2]
def art227c_lid2 : Strafbepaling := strafbaar sr!"227c" 2 art227c_lid1.straf

/-- Wat de onjuiste of verzwegen gegevens met de begroting van de Unie deden (art. 227c). -/
@[artikel "227c" 1, artikel "227c" 2]
inductive Begrotingsgevolg where
  | geen
  /-- Lid 1: middelen of activa zijn wederrechtelijk ontvangen of achtergehouden. -/
  | ontvangenOfAchtergehouden
  /-- Lid 2: de middelen zijn verminderd, bijvoorbeeld door minder douanerechten. -/
  | verminderd
  deriving DecidableEq, Repr

/-- Art. 227c: welk lid geldt? Valsheid in geschrift valt onder art. 225. -/
@[artikel "227c" 1, artikel "227c" 2]
def art227c_toepasselijk (f : Uitkeringsfeit) : Begrotingsgevolg → Option Strafbepaling
  | .geen => none
  | .ontvangenOfAchtergehouden => art227c_lid1.als (f.opzet && !f.doorValsheidInGeschrift && (f.onwareGegevensVerstrekt || f.gegevensVerzwegen))
  | .verminderd => art227c_lid2.als (f.opzet && !f.doorValsheidInGeschrift && (f.onwareGegevensVerstrekt || f.gegevensVerzwegen))

/-- **Een leugen over EU-subsidie die op tijd wordt ontdekt, valt niet onder art. 227c.** Dat artikel vraagt een gevolg; voor art. 227a is genoeg
dat de leugen kan bevoordelen. De straf is gelijk. -/
theorem art227c_gevolg (f : Uitkeringsfeit) (ho : f.opzet = true) (hk : f.kanBevoordelen = true) (hw : f.weetOfMoetVermoedenBelang = true)
    (hl : f.onwareGegevensVerstrekt = true) (hv : f.doorValsheidInGeschrift = false) :
    f.toepasselijk = some art227a ∧ art227c_toepasselijk f .geen = none ∧
    (art227c_toepasselijk f .ontvangenOfAchtergehouden).map (·.straf) = some art227a.straf := by
  simp [Uitkeringsfeit.toepasselijk, art227c_toepasselijk, Strafbepaling.als, ho, hk, hw, hl, hv]; decide

/-- Art. 228 lid 1: een valse verklaring van een arts of verloskundige. -/
@[artikel "228" 1]
def art228_lid1 : Strafbepaling := strafbaar sr!"228" 1 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 228 lid 2: om iemand in een psychiatrisch ziekenhuis te krijgen of houden. -/
@[artikel "228" 2]
def art228_lid2 : Strafbepaling := strafbaar sr!"228" 2 (gevangenisOfBoete (jaar 7 + maand 6) .vijfde)
/-- Art. 228: de arts of verloskundige, of wie de valse verklaring opzettelijk gebruikt (lid 3), krijgt dezelfde straf. -/
@[artikel "228" 1, artikel "228" 2, artikel "228" 3]
def art228_toepasselijk (opzet artsOfVerloskundigeGeeftAf gebruikt oogmerkOpname : Bool) : Option Strafbepaling :=
  (if oogmerkOpname then art228_lid2 else art228_lid1).als (opzet && (artsOfVerloskundigeGeeftAf || gebruikt))

/-- Art. 229 lid 1: een geneeskundige verklaring vervalsen om overheid of verzekeraars te misleiden. -/
@[artikel "229" 1]
def art229_lid1 : Strafbepaling := strafbaar sr!"229" 1 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 229 lid 2: zo'n verklaring gebruiken. -/
@[artikel "229" 2]
def art229_lid2 : Strafbepaling := strafbaar sr!"229" 2 art229_lid1.straf
/-- Art. 230 lid 1: een getuigschrift vervalsen. -/
@[artikel "230" 1]
def art230_lid1 : Strafbepaling := strafbaar sr!"230" 1 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 230 lid 2: zo'n getuigschrift gebruiken. -/
@[artikel "230" 2]
def art230_lid2 : Strafbepaling := strafbaar sr!"230" 2 art230_lid1.straf

/-- Art. 229 en 230: een vervalste geneeskundige verklaring (oogmerk: misleiding) of een vervalst getuigschrift (oogmerk: werk
of welwillendheid verkrijgen). -/
@[artikel "229" 1, artikel "229" 2, artikel "230" 1, artikel "230" 2]
def art229_230_toepasselijk (geneeskundig vervalst gebruikt oogmerk : Bool) : Option Strafbepaling :=
  if geneeskundig then art229_lid1.als (vervalst && oogmerk) <|> art229_lid2.als (gebruikt && oogmerk)
  else art230_lid1.als (vervalst && oogmerk) <|> art230_lid2.als gebruikt

/-- **Een vals getuigschrift is zes keer lichter dan een gewoon vals geschrift.** Art. 230 is een bijzondere bepaling (art. 55
lid 2), dus valsheid in een diploma levert hoogstens een jaar op en niet zes, als het oogmerk een baan is. -/
theorem art230_licht : 6 * art230_lid1.gevangenis = art225_lid1.gevangenis := by decide

/-- Art. 231 lid 1: een reisdocument of identiteitsbewijs vervalsen, op valse gegevens laten verstrekken of aan een ander
geven. -/
@[artikel "231" 1]
def art231_lid1 : Strafbepaling := strafbaar sr!"231" 1 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 231 lid 2: een vals, vermist of andermans document hebben of gebruiken. -/
@[artikel "231" 2]
def art231_lid2 : Strafbepaling := strafbaar sr!"231" 2 art231_lid1.straf
/-- Art. 231 lid 3: met het oogmerk van art. 225 lid 3 een derde hoger. -/
@[artikel "231" 3]
def art231_lid3 : Strafbepaling := strafbaar sr!"231" 3 art231_lid1.straf.terroristischVoorbereidend

/-- Wat iemand met een reisdocument of identiteitsbewijs doet. Bedoeld zijn een reisdocument, een identiteitsbewijs van art. 1
van de Wet op de identificatieplicht en een bewijs van een dienst van vitaal of nationaal belang. -/
@[artikel "231" 1, artikel "231" 2]
inductive Documentfeit where
  | vervalsen
  /-- Op valse persoonsgegevens laten verstrekken. -/
  | latenVerstrekken
  /-- Aan een derde geven om te gebruiken alsof het aan hem is verstrekt. -/
  | terBeschikkingStellen (oogmerkGebruik : Bool)
  /-- Een vals document afleveren of voorhanden hebben. -/
  | voorhanden (weetOfMoetVermoeden : Bool)
  | valsGebruiken (opzet : Bool)
  /-- Een als vermist opgegeven document, of een op andermans naam, gebruiken. -/
  | vermistOfAndermansGebruiken (opzettelijkEnWederrechtelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 231 lid 1: welke documenten beschermd zijn: elk reisdocument, een identiteitsbewijs van art. 1 van de Wet op de
identificatieplicht en een bewijs van een dienst van vitaal of nationaal belang (`vitaalBelang`). Een vals document is nooit echt
geldig; `d` beschrijft daarom wat het stuk lijkt te zijn. -/
@[artikel "231" 1]
def art231_document (d : WetOpDeIdentificatieplicht.Document) (vitaalBelang : Bool := false) : Bool :=
  (d matches .reisdocument ..) || WetOpDeIdentificatieplicht.art1_identiteitsbewijs d || vitaalBelang

/-- **Een nooddocument is geen identiteitsbewijs, maar vervalsing ervan valt wel onder art. 231.** Het artikel noemt reisdocumenten
apart. Een bibliotheekpas valt onder geen van beide. -/
theorem art231_nooddocument (g : Bool) :
    WetOpDeIdentificatieplicht.art1_identiteitsbewijs (.reisdocument .nooddocument g) = false ∧
    art231_document (.reisdocument .nooddocument g) = true ∧ art231_document .ander = false := by cases g <;> decide

/-- Art. 231: welk lid geldt bij dit document? -/
@[artikel "231" 1, artikel "231" 2, artikel "231" 3]
def Documentfeit.toepasselijk (f : Documentfeit) (document : WetOpDeIdentificatieplicht.Document) (vitaalBelang : Bool := false)
    (oogmerkTerroristischVoorbereiden : Bool := false) : Option Strafbepaling :=
  ((match f with
    | .vervalsen | .latenVerstrekken => some art231_lid1
    | .terBeschikkingStellen o => art231_lid1.als o
    | .voorhanden w => art231_lid2.als w
    | .valsGebruiken o | .vermistOfAndermansGebruiken o => art231_lid2.als o).map fun b =>
      if oogmerkTerroristischVoorbereiden then art231_lid3 else b).filter fun _ => art231_document document vitaalBelang

/-- **Een vals paspoort voor een aanslag heet geen voorbereidend misdrijf.** Art. 231 lid 3 verhoogt de straf net als art. 225
lid 3, maar art. 83b noemt alleen dat laatste. Hulp bij zo'n vervalsing valt daardoor niet als hulp bij een voorbereidend
misdrijf onder art. 134a. -/
theorem art231_lid3_nietInArt83b : art83b_voorbereidend art231_lid3.plaats = false ∧
    art83b_voorbereidend art225_lid3.plaats = true ∧ art231_lid3.straf = art225_lid3.straf := by decide

/-- Art. 231a lid 1: biometrische kenmerken of gegevens vervalsen. -/
@[artikel "231a" 1]
def art231a_lid1 : Strafbepaling := strafbaar sr!"231a" 1 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 231a lid 2: valse of andermans biometrische kenmerken gebruiken. -/
@[artikel "231a" 2]
def art231a_lid2 : Strafbepaling := strafbaar sr!"231a" 2 art231a_lid1.straf
/-- Art. 231a lid 3: met het oogmerk van art. 225 lid 3 een derde hoger. -/
@[artikel "231a" 3]
def art231a_lid3 : Strafbepaling := strafbaar sr!"231a" 3 art231a_lid1.straf.terroristischVoorbereidend

/-- Feiten rond biometrie, waar die iemands identiteit moet vaststellen. -/
@[artikel "231a"]
structure Biometriefeit where
  vervalst : Bool := false
  /-- Opzettelijk valse kenmerken gebruiken als echt. -/
  valseGebruikt : Bool := false
  /-- Opzettelijk andermans kenmerken gebruiken. -/
  andermansGebruikt : Bool := false
  oogmerkEigenIdentiteitVerhelen : Bool := false
  oogmerkAndermansIdentiteitVerhelen : Bool := false
  oogmerkAndermansIdentiteitMisbruiken : Bool := false
  /-- De verdenking op de ander, of juist niet op zichzelf, laten vallen. -/
  oogmerkVerdenkingVerleggen : Bool := false
  oogmerkTerroristischVoorbereiden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 231a: welk lid geldt? Bij gebruik (lid 2) ontbreekt het oogmerk om andermans identiteit te verhelen. -/
@[artikel "231a" 1, artikel "231a" 2, artikel "231a" 3]
def Biometriefeit.toepasselijk (f : Biometriefeit) : Option Strafbepaling :=
  (art231a_lid1.als (f.vervalst && (f.oogmerkEigenIdentiteitVerhelen || f.oogmerkAndermansIdentiteitVerhelen ||
        f.oogmerkAndermansIdentiteitMisbruiken)) <|>
    art231a_lid2.als ((f.valseGebruikt && (f.oogmerkEigenIdentiteitVerhelen || f.oogmerkAndermansIdentiteitMisbruiken)) ||
      (f.andermansGebruikt && f.oogmerkVerdenkingVerleggen))).map fun b =>
        if f.oogmerkTerroristischVoorbereiden then art231a_lid3 else b

/-- Art. 231b: identiteitsfraude met andere persoonsgegevens. -/
@[artikel "231b"]
def art231b : Strafbepaling := strafbaar sr!"231b" 0 (gevangenisOfBoete (jaar 5) .vijfde)
/-- Art. 231b: de bestanddelen. -/
@[artikel "231b"]
def art231b_vervuld (opzettelijkEnWederrechtelijk persoonsgegevensVanAnder biometrisch oogmerkVerhelenOfMisbruiken
    kanNadeelOntstaan : Bool) : Bool :=
  opzettelijkEnWederrechtelijk && persoonsgegevensVanAnder && !biometrisch && oogmerkVerhelenOfMisbruiken && kanNadeelOntstaan

/-- **Met andermans vingerafdruk zijn identiteit misbruiken valt tussen twee artikelen.** Art. 231b sluit biometrische gegevens
uit. Art. 231a lid 2 straft het gebruik van echte kenmerken van een ander alleen als het om het verleggen van een verdenking
gaat. -/
theorem biometrie_gat :
    ({ andermansGebruikt := true, oogmerkAndermansIdentiteitMisbruiken := true } : Biometriefeit).toepasselijk = none ∧
    art231b_vervuld true true true true true = false := by decide

/-- Art. 232 lid 1: een betaalinstrument, publiekskaart of drager van persoonsgegevens vervalsen. -/
@[artikel "232" 1]
def art232_lid1 : Strafbepaling := strafbaar sr!"232" 1 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 232 lid 2: een vals of door misdrijf verkregen instrument gebruiken of verhandelen. -/
@[artikel "232" 2]
def art232_lid2 : Strafbepaling := strafbaar sr!"232" 2 art232_lid1.straf
/-- Art. 232: welk lid geldt? Het oogmerk van lid 1 is zich of een ander te bevoordelen. -/
@[artikel "232" 1, artikel "232" 2]
def art232_toepasselijk (opzet vervalst oogmerkBevoordeling valsOfDoorMisdrijfVerkregen gebruikt verhandeld
    weetOfMoetVermoeden : Bool) : Option Strafbepaling :=
  art232_lid1.als (opzet && vervalst && oogmerkBevoordeling) <|>
    art232_lid2.als (opzet && valsOfDoorMisdrijfVerkregen && (gebruikt || (verhandeld && weetOfMoetVermoeden)))

/-- Art. 234 lid 1: middelen voor vervalsing of voor diefstal van betaalinstrumenten. -/
@[artikel "234" 1]
def art234_lid1 : Strafbepaling := strafbaar sr!"234" 1 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 234 lid 2: met het oogmerk van art. 225 lid 3 een derde hoger. -/
@[artikel "234" 2]
def art234_lid2 : Strafbepaling := strafbaar sr!"234" 2 art234_lid1.straf.terroristischVoorbereidend

/-- Art. 234 lid 1: voor welk misdrijf het middel bestemd moet zijn. De vermogensmisdrijven tellen alleen als zij een
niet-contant betaalinstrument opleveren. -/
@[artikel "234" 1]
def art234_doelmisdrijf (p : Wetsplaats) (betreftBetaalinstrument : Bool) : Bool :=
  (p.artikel == sr!"226" && p.lid == 1 && decide (2 ≤ p.onderdeel) && decide (p.onderdeel ≤ 5)) ||
    (srs!"231, 231a, 232".bevat p.artikel && p.lid == 1) || p.artikel == sr!"231b" ||
    (srs!"310, 311, 312, 317, 321, 326".bevat p.artikel && betreftBetaalinstrument)

/-- Art. 234: welk lid geldt voor wie het middel maakt, verhandelt of voorhanden heeft? -/
@[artikel "234" 1, artikel "234" 2]
def art234_toepasselijk (gedraging weetBestemming oogmerkTerroristischVoorbereiden : Bool) (doel : Wetsplaats)
    (betreftBetaalinstrument : Bool := false) : Option Strafbepaling :=
  (if oogmerkTerroristischVoorbereiden then art234_lid2 else art234_lid1).als
    (gedraging && weetBestemming && art234_doelmisdrijf doel betreftBetaalinstrument)

/-- **Gereedschap voor een valse notariële akte mag.** Art. 234 noemt van art. 226 alleen onder 2° tot en met 5°: authentieke
akten (1°) ontbreken, net als gewone geschriften (art. 225). Art. 46 helpt niet, want op beide staat minder dan acht jaar. -/
theorem art234_zonderAkte : art234_doelmisdrijf ⟨sr!"226", 1, 1⟩ false = false ∧ art234_doelmisdrijf ⟨sr!"226", 1, 5⟩ false = true ∧
    art234_doelmisdrijf art225_lid1.plaats false = false ∧ art226_lid1.voorbereidingStrafbaar = false ∧
    art225_lid1.voorbereidingStrafbaar = false := by decide

/-- Art. 235: de bijkomende straffen van titel XII. -/
@[artikel "235" 1, artikel "235" 2]
def art235_bijkomend (a : Artikelnr) (inBeroepBegaan : Bool) : Bijkomend where
  beroep := inBeroepBegaan && TitelBoek2.XII.artikelen.bevat a
  rechten := if srs!"225 t/m 232, 234".bevat a then rechten1_2_4 else []

/-- De strafbepalingen van titel XII. -/
def titelXII : List Strafbepaling :=
  [art225_lid1, art225_lid2, art225_lid3, art226_lid1, art226_lid2, art227_lid1, art227_lid2, art227a, art227b, art227c_lid1,
   art227c_lid2, art228_lid1,
   art228_lid2, art229_lid1, art229_lid2, art230_lid1, art230_lid2, art231_lid1, art231_lid2, art231_lid3, art231a_lid1,
   art231a_lid2, art231a_lid3, art231b, art232_lid1, art232_lid2, art234_lid1, art234_lid2]

/-! ## Titel XIII: burgerlijke staat -/

/-- Art. 236: verduistering van staat. -/
@[artikel "236" 1]
def art236 : Strafbepaling := strafbaar sr!"236" 1 (gevangenisOfBoete (jaar 5) .vierde)
/-- Art. 236 lid 1: door enige handeling andermans afstamming opzettelijk onzeker maken. -/
@[artikel "236" 1]
def art236_vervuld (opzet afstammingVanAnderOnzekerGemaakt : Bool) : Bool := opzet && afstammingVanAnderOnzekerGemaakt

/-- Hoe ver de burgerlijke procedure over de staat is (art. 236 lid 3). -/
@[artikel "236" 3]
inductive Staatsprocedure where
  | geenVerzoek
  | lopend
  /-- Onvoldoende voortgang door stilzitten; de burgerlijke rechter heeft wel of niet een begin van bewijs aangenomen. -/
  | stilgevallen (beginVanBewijs : Bool)
  | eindbeslissing
  deriving DecidableEq, Repr

/-- Art. 236 lid 3: kan de vervolging beginnen? -/
@[artikel "236" 3]
def Staatsprocedure.vervolgbaar : Staatsprocedure → Bool
  | .eindbeslissing => true
  | .stilgevallen b => b
  | _ => false

/-- Art. 237 lid 1: een dubbel huwelijk. -/
@[artikel "237" 1]
def art237_lid1 : Strafbepaling := strafbaar sr!"237" 1 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 237 lid 2: en de gehuwde staat is verzwegen. -/
@[artikel "237" 2]
def art237_lid2 : Strafbepaling := strafbaar sr!"237" 2 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 238: een ander huwelijksbeletsel verzwijgen. -/
@[artikel "238"]
def art238 : Strafbepaling := strafbaar sr!"238" 0 (gevangenisOfBoete (jaar 4) .vierde)

/-- Wie het huwelijk aangaat. -/
@[artikel "237" 1, artikel "237" 2, artikel "238"]
inductive Huwelijkspartij where
  /-- Zelf al gehuwd (art. 237 lid 1 onder 1° en lid 2). -/
  | gehuwde (opzet verzwegen : Bool)
  /-- Weet dat de ander al gehuwd is (art. 237 lid 1 onder 2°). -/
  | wederpartijDieWeet
  /-- Ongehuwd, met een opzettelijk verzwegen beletsel, waarop het huwelijk nietig is verklaard (art. 238). -/
  | ongehuwdeMetBeletsel (opzettelijkVerzwegen nietigverklaard : Bool)
  deriving DecidableEq, Repr

/-- Art. 237 en 238: welke bepaling geldt? -/
@[artikel "237" 1, artikel "237" 2, artikel "238"]
def Huwelijkspartij.toepasselijk : Huwelijkspartij → Option Strafbepaling
  | .gehuwde o v => (if v then art237_lid2 else art237_lid1).als o
  | .wederpartijDieWeet => some art237_lid1
  | .ongehuwdeMetBeletsel o n => art238.als (o && n)

/-- Art. 236 lid 2 en 237 lid 3: ontzetting van rechten; art. 238 kent die niet. -/
@[artikel "236" 2, artikel "237" 3]
def titelXIII_bijkomend (a : Artikelnr) : Bijkomend := if srs!"236, 237".bevat a then { rechten := rechten1_2_4 } else {}

/-- De strafbepalingen van titel XIII. -/
def titelXIII : List Strafbepaling := [art236, art237_lid1, art237_lid2, art238]

/-- Alles wat als identiteitsbewijs telt, is ook tegen vervalsing beschermd. -/
theorem art231_beschermtIdentiteitsbewijs (d : WetOpDeIdentificatieplicht.Document)
    (h : WetOpDeIdentificatieplicht.art1_identiteitsbewijs d = true) :
    Documentfeit.vervalsen.toepasselijk d = some art231_lid1 := by
  simp [Documentfeit.toepasselijk, art231_document, h]

end Wetgeving.WetboekVanStrafrecht
