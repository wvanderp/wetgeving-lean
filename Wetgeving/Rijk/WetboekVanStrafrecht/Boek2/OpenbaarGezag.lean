import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Deelneming
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbareOrde
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Toezegging
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek4.Gedragsaanwijzing

/-!
# Wetboek van Strafrecht, Boek 2, titel VIII en IX: openbaar gezag en meineed (art. 177–207b)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

Art. 177a is vervallen. Wie ambtenaar of rechter is, staat in art. 84 (`Functionaris`).
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 177–178a: omkoping -/

/-- Art. 177 lid 1: een ambtenaar omkopen. -/
@[artikel "177" 1]
def art177_lid1 : Strafbepaling := strafbaar sr!"177" 1 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 177 lid 2: iemand omkopen die ambtenaar gaat worden. -/
@[artikel "177" 2]
def art177_lid2 : Strafbepaling := strafbaar sr!"177" 2 art177_lid1.straf
/-- Art. 178 lid 1: een rechter omkopen. -/
@[artikel "178" 1]
def art178_lid1 : Strafbepaling := strafbaar sr!"178" 1 (gevangenisOfBoete (jaar 9) .vijfde)
/-- Art. 178 lid 2: om een veroordeling in een strafzaak te krijgen. -/
@[artikel "178" 2]
def art178_lid2 : Strafbepaling := strafbaar sr!"178" 2 (gevangenisOfBoete (jaar 12) .vijfde)

/-- Wie wordt omgekocht (art. 177, 178 en 178a). -/
@[artikel "177", artikel "178", artikel "178a"]
inductive Omgekochte where
  /-- Een ambtenaar, ook van een vreemde staat of volkenrechtelijke organisatie (art. 178a lid 1). -/
  | ambtenaar
  /-- Een voormalige ambtenaar (art. 178a lid 2). -/
  | voormaligAmbtenaar
  /-- Iemand met uitzicht op een overheidsbaan (art. 177 lid 2). -/
  | aankomend (dienstverbandGevolgd : Bool)
  /-- Een rechter, ook van een vreemde staat of volkenrechtelijke organisatie (art. 178a lid 3). -/
  | rechter
  | ander
  deriving DecidableEq, Repr

/-- Waarom de gift, belofte of dienst wordt gegeven. -/
@[artikel "177" 1, artikel "178" 1, artikel "178" 2]
inductive Omkoopdoel where
  /-- Art. 177 lid 1 onder 1°: hem bewegen in zijn bediening iets te doen of na te laten. -/
  | bewegen
  /-- Onder 2°: wegens wat hij in zijn bediening deed of naliet. -/
  | beloning
  /-- Art. 178 lid 1: invloed op de beslissing in een zaak. -/
  | beslissing
  /-- Art. 178 lid 2: een veroordeling in een strafzaak. -/
  | veroordeling
  deriving DecidableEq, Repr

/-- Art. 177–178a: welke bepaling geldt voor wie een gift of belofte doet, of een dienst verleent of aanbiedt? Lid 5 van
beide artikelen (ten behoeve van een buitenlandse mogendheid) staat in `Strafbepaling.voorMogendheid`. -/
@[artikel "177" 1, artikel "177" 2, artikel "178" 1, artikel "178" 2, artikel "178a" 1, artikel "178a" 2, artikel "178a" 3]
def omkoping_toepasselijk (giftBelofteOfDienst : Bool) (aan : Omgekochte) (doel : Omkoopdoel) : Option Strafbepaling :=
  if giftBelofteOfDienst then match aan, doel with
    | .ambtenaar, .bewegen | .ambtenaar, .beloning | .voormaligAmbtenaar, .beloning => some art177_lid1
    | .aankomend g, .bewegen => art177_lid2.als g
    | .rechter, .beslissing => some art178_lid1
    | .rechter, .veroordeling => some art178_lid2
    | _, _ => none
  else none

/-- **Wie een aankomend ambtenaar beloont, gaat vrijuit.** Lid 2 van art. 177 verwijst alleen naar het bewegen (lid 1 onder
1°); een voormalig ambtenaar telt juist alleen bij de beloning. -/
theorem omkoping_tijdstip : omkoping_toepasselijk true (.aankomend true) .beloning = none ∧
    omkoping_toepasselijk true .voormaligAmbtenaar .bewegen = none := by decide

/-- Art. 177 lid 3 en 4 en 178 lid 3 en 4: de bijkomende straffen bij omkoping. -/
@[artikel "177" 3, artikel "177" 4, artikel "178" 3, artikel "178" 4]
def omkoping_bijkomend (inBeroepBegaan : Bool) : Bijkomend := { rechten := rechten1_2_4, beroep := inBeroepBegaan }

/-- **Een ambtenaar omkopen voor een vreemde staat verjaart pas na twintig jaar.** Met een derde erbij komt het maximum van zes op acht jaar, en
dan is ook voorbereiding strafbaar. -/
theorem omkoping_mogendheid :
    let b := art177_lid1.voorMogendheid true
    b.gevangenis = jaar 8 ∧ b.verjaring = some 20 ∧ art177_lid1.verjaring = some 12 ∧ b.voorbereidingStrafbaar = true := by decide

/-! ## Art. 179–183: dwang en wederspannigheid -/

/-- Art. 179 lid 1: een ambtenaar dwingen. -/
@[artikel "179" 1]
def art179 : Strafbepaling := strafbaar sr!"179" 1 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 179 lid 2: ontzetting van rechten en van het beroep waarin het misdrijf is begaan. -/
@[artikel "179" 2]
def art179_bijkomend (inBeroepBegaan : Bool) : Bijkomend := { rechten := rechten1_2_4, beroep := inBeroepBegaan }
/-- Art. 180: wederspannigheid. -/
@[artikel "180"]
def art180 : Strafbepaling := strafbaar sr!"180" 0 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 181 onder 1°: enig lichamelijk letsel. -/
@[artikel "181"]
def art181_onder1 : Strafbepaling := strafbaar sr!"181" 0 (gevangenisOfBoete (jaar 5) .vierde) 1
/-- Art. 181 onder 2°: zwaar lichamelijk letsel. -/
@[artikel "181"]
def art181_onder2 : Strafbepaling := strafbaar sr!"181" 0 (gevangenisOfBoete (jaar 7 + maand 6) .vijfde) 2
/-- Art. 181 onder 3°: de dood. -/
@[artikel "181"]
def art181_onder3 : Strafbepaling := strafbaar sr!"181" 0 (gevangenisOfBoete (jaar 12) .vijfde) 3
/-- Art. 182 lid 1: met verenigde krachten. -/
@[artikel "182" 1]
def art182_lid1 : Strafbepaling := strafbaar sr!"182" 1 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 182 lid 2 onder 1°: enig lichamelijk letsel. -/
@[artikel "182" 2]
def art182_lid2_onder1 : Strafbepaling := strafbaar sr!"182" 2 (gevangenisOfBoete (jaar 7 + maand 6) .vijfde) 1
/-- Art. 182 lid 2 onder 2°: zwaar lichamelijk letsel. -/
@[artikel "182" 2]
def art182_lid2_onder2 : Strafbepaling := strafbaar sr!"182" 2 (gevangenisOfBoete (jaar 12) .vijfde) 2
/-- Art. 182 lid 2 onder 3°: de dood. -/
@[artikel "182" 2]
def art182_lid2_onder3 : Strafbepaling := strafbaar sr!"182" 2 (gevangenisOfBoete (jaar 15) .vijfde) 3

/-- Wie als ambtenaar geldt bij art. 179–182, 184 en 185 (art. 183, 184 en 185a). -/
@[artikel "183", artikel "184" 2, artikel "184" 3, artikel "185a"]
inductive Gezagsdrager where
  | ambtenaar
  /-- Art. 183 en 184 lid 3: schipper of gezagvoerder die een bevoegdheid of plicht uit het Wetboek van Strafvordering
  uitoefent. -/
  | schipperOfGezagvoerder (krachtensStrafvordering : Bool)
  /-- Art. 183, tweede zin: iemand aan boord van een installatie; alleen wie daar volgens art. 136a lid 2 van dat wetboek schipper is, telt. -/
  | opInstallatie (rol : WetboekVanStrafvordering.AanBoord) (krachtensStrafvordering : Bool)
  /-- Art. 185a: iemand in de openbare dienst van een vreemde staat of volkenrechtelijke organisatie. -/
  | buitenlandsFunctionaris (toegelatenInNederland : Bool)
  /-- Art. 184 lid 2: krachtens wettelijk voorschrift belast met enige openbare dienst. -/
  | openbareDienst
  | geen
  deriving DecidableEq, Repr

/-- Art. 183 en 185a: beschermd tegen dwang en wederspannigheid? -/
@[artikel "183", artikel "185a"]
def Gezagsdrager.beschermd : Gezagsdrager → Bool
  | .ambtenaar => true
  | .schipperOfGezagvoerder k => k
  | .opInstallatie rol k => rol.schipper && k
  | .buitenlandsFunctionaris t => t
  | .openbareDienst | .geen => false

/-- Verzet tegen het gezag. -/
@[artikel "179", artikel "180"]
structure Verzet where
  tegen : Gezagsdrager := .ambtenaar
  geweldOfBedreiging : Bool := false
  /-- Art. 179: een andere feitelijkheid, of bedreiging daarmee. -/
  feitelijkheid : Bool := false
  /-- Art. 179: gedwongen tot een ambtsverrichting, of tot nalaten van een rechtmatige. -/
  gedwongen : Bool := false
  /-- Art. 180: verzet tegen de rechtmatige uitoefening van de bediening, of tegen wie daarbij helpt. -/
  verzetTegenRechtmatigeUitoefening : Bool := false
  /-- Het aantal personen dat met verenigde krachten optreedt. -/
  personen : Nat := 1
  /-- Het gevolg. Bij art. 182 telt alleen wat de dader zelf deed. -/
  gevolg : Letselgevolg := .geen
  deriving DecidableEq, Repr

/-- Art. 179: de bestanddelen. -/
@[artikel "179"]
def Verzet.dwang (v : Verzet) : Bool := v.tegen.beschermd && (v.geweldOfBedreiging || v.feitelijkheid) && v.gedwongen

/-- Art. 180: de bestanddelen. -/
@[artikel "180"]
def Verzet.wederspannig (v : Verzet) : Bool :=
  v.tegen.beschermd && v.geweldOfBedreiging && v.verzetTegenRechtmatigeUitoefening

/-- Art. 179–182: welke bepaling geldt? -/
@[artikel "179", artikel "180", artikel "181", artikel "182" 1, artikel "182" 2]
def Verzet.toepasselijk (v : Verzet) : Option Strafbepaling :=
  if v.dwang || v.wederspannig then
    some <| if 2 ≤ v.personen then match v.gevolg with
        | .geen => art182_lid1 | .letsel => art182_lid2_onder1 | .zwaarLetsel => art182_lid2_onder2 | .dood => art182_lid2_onder3
      else match v.gevolg with
        | .geen => if v.dwang then art179 else art180
        | .letsel => art181_onder1 | .zwaarLetsel => art181_onder2 | .dood => art181_onder3
  else none

/-- **Samen of met letsel verdwijnt het verschil tussen dwang en wederspannigheid.** Alleen gepleegd is dwang vier keer zo
zwaar bedreigd als wederspannigheid. Met een ander erbij staat op beide zes jaar: voor wederspannigheid een
verzesvoudiging. -/
theorem wederspannigheid_sprong :
    let w : Verzet := { geweldOfBedreiging := true, verzetTegenRechtmatigeUitoefening := true }
    let d : Verzet := { geweldOfBedreiging := true, gedwongen := true }
    d.toepasselijk.map (·.gevangenis) = some (4 * jaar 1) ∧ w.toepasselijk.map (·.gevangenis) = some (jaar 1) ∧
    ({ w with personen := 2 } : Verzet).toepasselijk = ({ d with personen := 2 } : Verzet).toepasselijk ∧
    ({ w with personen := 2 } : Verzet).toepasselijk.map (·.gevangenis) = some (6 * jaar 1) := by decide

/-- **Wie een ambtenaar dwingt, kan dezelfde rechten verliezen als wie hem omkoopt.** Dat geldt sinds 1 januari 2026. -/
theorem art179_alsOmkoping (b : Bool) : art179_bijkomend b = omkoping_bijkomend b := rfl

/-! ## Art. 184–187: bevelen, samenscholing en bekendmakingen -/

/-- Art. 184 lid 1: een ambtelijk bevel niet opvolgen of een ambtshandeling verijdelen. -/
@[artikel "184" 1]
def art184 : Strafbepaling := strafbaar sr!"184" 1 (gevangenisOfBoete (maand 3) .tweede)

/-- De feiten van art. 184. -/
@[artikel "184" 1]
structure Bevelsweigering where
  opzet : Bool
  /-- Het bevel of de vordering is krachtens wettelijk voorschrift gedaan. -/
  bevelKrachtensWet : Bool := false
  nietOpgevolgd : Bool := false
  /-- Een handeling ter uitvoering van een wettelijk voorschrift belet, belemmerd of verijdeld. -/
  handelingBelemmerd : Bool := false
  door : Gezagsdrager
  /-- De ambtenaar houdt toezicht, of spoort strafbare feiten op of onderzoekt ze. -/
  toezichtOfOpsporing : Bool := true
  /-- Lid 4: dagen sinds een eerdere veroordeling voor hetzelfde misdrijf onherroepelijk werd. -/
  dagenSindsVeroordeling : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 184: de bestanddelen. Lid 2 stelt ieder die met een openbare dienst is belast gelijk, maar alleen voor het bevel
("het eerste gedeelte"), niet voor het belemmeren van een handeling. -/
@[artikel "184" 1, artikel "184" 2, artikel "184" 3, artikel "185a"]
def Bevelsweigering.vervuld (b : Bevelsweigering) : Bool :=
  let bevel := b.bevelKrachtensWet && b.nietOpgevolgd
  b.opzet && match b.door with
    | .ambtenaar => b.toezichtOfOpsporing && (bevel || b.handelingBelemmerd)
    | .openbareDienst => bevel
    | g => g.beschermd && (bevel || b.handelingBelemmerd)

/-- Art. 184: de straf, een derde hoger bij herhaling binnen twee jaar (lid 4). -/
@[artikel "184" 1, artikel "184" 4]
def Bevelsweigering.toepasselijk (b : Bevelsweigering) : Option Strafbepaling :=
  (art184.derdeHogerAls (b.dagenSindsVeroordeling.any fun d => decide (d < jaar 2))).als b.vervuld

/-- Herhaling binnen twee jaar: vier maanden in plaats van drie. -/
example : ({ opzet := true, bevelKrachtensWet := true, nietOpgevolgd := true, door := .ambtenaar
             dagenSindsVeroordeling := some 100 } : Bevelsweigering).toepasselijk.map (·.gevangenis) = some (maand 4) := by decide

/-- Art. 184a lid 1: een gedragsaanwijzing van de officier van justitie overtreden. -/
@[artikel "184a" 1]
def art184a_lid1 : Strafbepaling := strafbaar sr!"184a" 1 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 184a lid 2: een bevel van de rechter bij een verboden rechtspersoon overtreden. -/
@[artikel "184a" 2]
def art184a_lid2 : Strafbepaling := strafbaar sr!"184a" 2 (gevangenisOfBoete (jaar 1) .derde)

/-- Art. 184a: welk lid geldt? `overtreden`: de gedragsaanwijzing van art. 509hh Wetboek van Strafvordering. Interpretatiekeuze: alleen een
rechtmatig gegeven aanwijzing telt; de andere lezing laat de rechtmatigheid aan de beroepsprocedure over. -/
@[artikel "184a" 1, artikel "184a" 2]
def art184a_toepasselijk (opzet : Bool) (overtreden : Option WetboekVanStrafvordering.Overlastaanwijzing) (bevelArt20Boek2BW : Bool) :
    Option Strafbepaling :=
  art184a_lid1.als (opzet && overtreden.any (·.rechtmatig)) <|> art184a_lid2.als (opzet && bevelArt20Boek2BW)

/-- **Zonder vervolging is de vierde maand vrij.** Een gedragsaanwijzing die wordt verlengd terwijl er niet wordt vervolgd, is niet rechtmatig
gegeven; wie haar schendt, is niet strafbaar. -/
theorem art184a_verlengdZonderVervolging (a : WetboekVanStrafvordering.Overlastaanwijzing) (h : a.verlengingen ≠ []) (hv : a.vervolgd = false) :
    art184a_toepasselijk true (some a) false = none := by
  have hr : a.rechtmatig = false := by simp [WetboekVanStrafvordering.Overlastaanwijzing.rechtmatig, h, hv]
  simp [art184a_toepasselijk, hr, Strafbepaling.als]

/-- Art. 185: opschudding maken en na bevel niet weggaan. -/
@[artikel "185"]
def art185 : Strafbepaling := strafbaar sr!"185" 0 (gevangenisOfBoete 14 .tweede)
/-- Art. 185: bij een terechtzitting of waar een ambtenaar in het openbaar rechtmatig werkt. -/
@[artikel "185", artikel "185a"]
def art185_vervuld (bijZittingOfAmbtenaarInOpenbaar veroorzaaktOpschudding gaatNietWegNaBevel : Bool) : Bool :=
  bijZittingOfAmbtenaarInOpenbaar && veroorzaaktOpschudding && gaatNietWegNaBevel

/-- Art. 186: samenscholing. -/
@[artikel "186"]
def art186 : Strafbepaling := strafbaar sr!"186" 0 (gevangenisOfBoete (maand 3) .tweede)
/-- Art. 186: pas na het derde bevel. -/
@[artikel "186"]
def art186_vervuld (opzet volksoploop verwijdertZichOnmiddellijk : Bool) (bevelen : Nat) : Bool :=
  opzet && volksoploop && decide (3 ≤ bevelen) && !verwijdertZichOnmiddellijk

/-- **Bij een oploop kan één bevel al genoeg zijn.** Art. 186 wacht op het derde bevel, maar wie een wettelijk gegeven bevel van
een toezichthouder weigert, valt meteen onder art. 184, met dezelfde straf. -/
theorem art186_naast184 : art186_vervuld true true false 1 = false ∧
    ({ opzet := true, bevelKrachtensWet := true, nietOpgevolgd := true, door := .ambtenaar } : Bevelsweigering).vervuld = true ∧
    art186.straf = art184.straf := by decide

/-- Art. 187: een openbare bekendmaking van het gezag beschadigen. -/
@[artikel "187"]
def art187 : Strafbepaling := strafbaar sr!"187" 0 (gevangenisOfBoete (maand 1) .tweede)
/-- Art. 187: de bestanddelen. -/
@[artikel "187"]
def art187_vervuld (bekendmakingBevoegdGezag wederrechtelijkBeschadigd oogmerkKennisnemingBeletten : Bool) : Bool :=
  bekendmakingBevoegdGezag && wederrechtelijkBeschadigd && oogmerkKennisnemingBeletten

/-! ## Art. 188–191: misleiden en tegenwerken van justitie -/

/-- Art. 188: valse aangifte of klacht. -/
@[artikel "188"]
def art188 : Strafbepaling := strafbaar sr!"188" 0 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 188: de bestanddelen. -/
@[artikel "188"]
def art188_vervuld (aangifteOfKlacht feitNietGepleegd weetDat : Bool) : Bool := aangifteOfKlacht && feitNietGepleegd && weetDat

/-- Art. 189 lid 1: begunstiging van een verdachte of dader. -/
@[artikel "189" 1]
def art189_lid1 : Strafbepaling := strafbaar sr!"189" 1 (gevangenisOfBoete (maand 6) .derde)
/-- Art. 189 lid 2: bij een terroristisch misdrijf. -/
@[artikel "189" 2]
def art189_lid2 : Strafbepaling := strafbaar sr!"189" 2 (gevangenisOfBoete (jaar 4) .vijfde)

/-- Art. 189 lid 1: hoe iemand begunstigt. -/
@[artikel "189" 1]
inductive Begunstiging where
  /-- 1°: een dader of verdachte opzettelijk verbergen of helpen ontkomen. -/
  | verbergen (opzet : Bool)
  /-- 2°: sporen vernietigen, wegmaken, verbergen of onttrekken. -/
  | sporenWissen (oogmerkBedekkenOfBeletten : Bool)
  /-- 3°: voorwerpen die als bewijs of voor ontneming (art. 36e) dienen, onttrekken, of de inbeslagneming door
  tips verijdelen. -/
  | inbeslagnemingBeletten (opzetEnOogmerk : Bool)
  deriving DecidableEq, Repr

/-- Is aan de subjectieve kant van het onderdeel voldaan? -/
@[artikel "189" 1]
def Begunstiging.vervuld : Begunstiging → Bool
  | .verbergen o | .sporenWissen o | .inbeslagnemingBeletten o => o

/-- Art. 189 lid 3: wie zichzelf, een bloed- of aanverwant, of een echtgenoot of gewezen echtgenoot tegen vervolging beschermt.
Een beroepsgeheim geeft hier geen vrijstelling, anders dan in art. 137. -/
@[artikel "189" 3]
def Verwant.magBegunstigen (v : Verwant) : Bool := v.vrijgesteld && v != .beroepsgeheim

/-- Art. 189: welk lid geldt? Lid 4 stelt functionarissen van internationale gerechten en toegelaten vreemde functionarissen
gelijk met justitie en politie; dat raakt alleen de vraag wie nasporing doet en blijft invoer. -/
@[artikel "189" 1, artikel "189" 2, artikel "189" 3, artikel "189" 4]
def art189_toepasselijk (b : Begunstiging) (misdrijf : Wetsplaats) (o : Oogmerk) (voor : Verwant) : Option Strafbepaling :=
  (if terroristischMisdrijf misdrijf o then art189_lid2 else art189_lid1).als (b.vervuld && !voor.magBegunstigen)

/-- **Een zwager verbergen mag, een neef niet.** De zijlijn telt tot en met de derde graad; ook voor de zwaarste misdrijven. -/
theorem art189_graad (b : Begunstiging) (m : Wetsplaats) (o : Oogmerk) (h : b.vervuld = true) :
    art189_toepasselijk b m o (.zijlijn 2) = none ∧ (art189_toepasselijk b m o (.zijlijn 4)).isSome = true := by
  simp [art189_toepasselijk, Strafbepaling.als, h, Verwant.magBegunstigen, Verwant.vrijgesteld]

/-- Art. 189a lid 1: een vervoermiddel van een verborgen ruimte voorzien. -/
@[artikel "189a" 1]
def art189a_lid1 : Strafbepaling := strafbaar sr!"189a" 1 (gevangenisOfBoete (jaar 2) .derde)
/-- Art. 189a lid 2: zo'n vervoermiddel voorhanden hebben. -/
@[artikel "189a" 2]
def art189a_lid2 : Strafbepaling := strafbaar sr!"189a" 2 art189a_lid1.straf
/-- Art. 189a lid 3: van het inbouwen een beroep of gewoonte maken. -/
@[artikel "189a" 3]
def art189a_lid3 : Strafbepaling := strafbaar sr!"189a" 3 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 189a: welk lid geldt? `kennelijkBestemd`: de ruimte is kennelijk bestemd om de opsporing van strafbare feiten te beletten of te
bemoeilijken. Er hoeft niets in te liggen. -/
@[artikel "189a" 1, artikel "189a" 2, artikel "189a" 3]
def art189a_toepasselijk (kennelijkBestemd opzettelijkIngebouwd voorhandenMetWetenschap beroepOfGewoonte : Bool) : Option Strafbepaling :=
  (if beroepOfGewoonte then art189a_lid3 else art189a_lid1).als (kennelijkBestemd && opzettelijkIngebouwd) <|>
    art189a_lid2.als (kennelijkBestemd && voorhandenMetWetenschap)

/-- **De koerier met een lege geheime bergplaats is strafbaar; alleen de bouwer krijgt meer als hij er zijn beroep van maakt.** -/
theorem art189a_koerier : art189a_toepasselijk true false true true = some art189a_lid2 ∧
    art189a_toepasselijk true true false true = some art189a_lid3 ∧ art189a_toepasselijk true false false true = none := by decide

/-- Art. 190: een gerechtelijke lijkschouwing verhinderen. -/
@[artikel "190"]
def art190 : Strafbepaling := strafbaar sr!"190" 0 (gevangenisOfBoete (maand 6) .derde)
/-- Art. 190: opzettelijk beletten, belemmeren of verijdelen. -/
@[artikel "190"]
def art190_vervuld (opzet gerechtelijkeLijkschouwing belemmerd : Bool) : Bool := opzet && gerechtelijkeLijkschouwing && belemmerd

/-- Art. 191: een gevangene bevrijden. -/
@[artikel "191"]
def art191 : Strafbepaling := strafbaar sr!"191" 0 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 191: ook hulp bij zelfbevrijding. -/
@[artikel "191"]
def art191_vervuld (opzet rechtmatigVanVrijheidBeroofd bevrijdt helptBijZelfbevrijding : Bool) : Bool :=
  opzet && rechtmatigVanVrijheidBeroofd && (bevrijdt || helptBijZelfbevrijding)

/-! ## Art. 192–195: getuigen, enquêtes, stukken en faillissement -/

/-- Art. 192 lid 1 onder 1°: een getuigplicht schenden in een strafzaak. -/
@[artikel "192" 1]
def art192_lid1_onder1 : Strafbepaling := strafbaar sr!"192" 1 (gevangenisOfBoete (maand 6) .derde) 1
/-- Art. 192 lid 1 onder 2°: in een andere zaak. -/
@[artikel "192" 1]
def art192_lid1_onder2 : Strafbepaling := strafbaar sr!"192" 1 (gevangenisOfBoete (maand 4) .tweede) 2
/-- Art. 192 lid 2: na een afspraak met de officier van justitie. -/
@[artikel "192" 2]
def art192_lid2 : Strafbepaling := strafbaar sr!"192" 2 (gevangenisOfBoete (jaar 1) .vijfde)

/-- Wie als getuige, deskundige of tolk is opgeroepen. -/
@[artikel "192"]
structure Opgeroepene where
  strafzaak : Bool
  opzettelijkNietVoldaan : Bool := true
  /-- Lid 2: een getuige die weigert te verklaren na een afspraak met de officier; `some true`: de rechter-commissaris vond haar rechtmatig
  (art. 226h lid 3 of 226k lid 1 Sv). -/
  afspraak : Option Bool := none
  /-- Lid 3: partij in een burgerlijke procedure, als getuige gehoord, die weigert te antwoorden. -/
  partijInBurgerlijkeZaak : Bool := false
  deriving DecidableEq, Repr

/-- Art. 192 lid 2: is er een afspraak? Pas na het oordeel van de rechter-commissaris. -/
@[artikel "192" 2]
def Opgeroepene.afspraakMetOfficier (g : Opgeroepene) : Bool := g.afspraak.any WetboekVanStrafvordering.art226h_lid3_totStand

/-- Art. 192 naar de letter: lid 3 zondert de procespartij uit van "het vorige lid", dus van lid 2. -/
@[artikel "192" 1, artikel "192" 2, artikel "192" 3]
def Opgeroepene.letterlijk (g : Opgeroepene) : Option Strafbepaling :=
  if !g.opzettelijkNietVoldaan then none
  else if g.afspraakMetOfficier && !g.partijInBurgerlijkeZaak then some art192_lid2
  else some (if g.strafzaak then art192_lid1_onder1 else art192_lid1_onder2)

/-- Art. 192 zoals bedoeld: lid 3 ziet op lid 1. Alleen daar komt een procespartij in een burgerlijke zaak voor.
Vermoedelijk is lid 2 later tussengevoegd en "het vorige lid" blijven staan. Wij rekenen met deze lezing. -/
@[artikel "192" 1, artikel "192" 2, artikel "192" 3]
def Opgeroepene.toepasselijk (g : Opgeroepene) : Option Strafbepaling :=
  if !g.opzettelijkNietVoldaan then none
  else if g.afspraakMetOfficier then some art192_lid2
  else if g.strafzaak then some art192_lid1_onder1
  else art192_lid1_onder2.als (!g.partijInBurgerlijkeZaak)

/-- **"Het vorige lid" wijst naar het verkeerde lid.** Letterlijk is een zwijgende procespartij strafbaar, en geldt de
uitzondering alleen voor de kroongetuige, die geen partij in een burgerlijke zaak is. -/
@[verkeerdeVerwijzing in "192" lid 3, staat "192" lid 2, bedoeld "192" lid 1]
theorem art192_lid3_verkeerdeVerwijzing :
    ({ strafzaak := false, partijInBurgerlijkeZaak := true } : Opgeroepene).letterlijk = some art192_lid1_onder2 ∧
    ({ strafzaak := false, partijInBurgerlijkeZaak := true } : Opgeroepene).toepasselijk = none := by decide

/-- Art. 192a: een enquêtecommissie inzage in documenten weigeren. -/
@[artikel "192a"]
def art192a : Strafbepaling := strafbaar sr!"192a" 0 (gevangenisOfBoete (maand 4) .tweede)
/-- Art. 192b: een enquêtecommissie schriftelijke inlichtingen weigeren. -/
@[artikel "192b"]
def art192b : Strafbepaling := strafbaar sr!"192b" 0 (gevangenisOfBoete (maand 3) .tweede)
/-- Art. 192c: een enquêtecommissie de toegang tot een plaats beletten. -/
@[artikel "192c"]
def art192c : Strafbepaling := strafbaar sr!"192c" 0 (gevangenisOfBoete (maand 3) .tweede)

/-- Wat iemand een parlementaire enquêtecommissie weigert. -/
@[artikel "192a", artikel "192b", artikel "192c"]
inductive Enqueteweigering where
  | documenten | schriftelijkeInlichtingen | toegang
  deriving DecidableEq, Repr

/-- Art. 192a–192c: welke bepaling geldt? -/
@[artikel "192a", artikel "192b", artikel "192c"]
def Enqueteweigering.toepasselijk (e : Enqueteweigering) (opzet : Bool) : Option Strafbepaling :=
  (match e with | .documenten => art192a | .schriftelijkeInlichtingen => art192b | .toegang => art192c).als opzet

/-- Art. 192d: een Kamerlid, minister of staatssecretaris wordt voor art. 192 tot en met 192c niet vervolgd. -/
@[artikel "192d"]
def art192d_vervolgbaar (a : Artikelnr) (kamerlidMinisterOfStaatssecretaris : Bool) : Bool :=
  !(kamerlidMinisterOfStaatssecretaris && srs!"192 t/m 192c".bevat a)

/-- **De uitzondering reikt verder dan de enquête.** Art. 192d noemt ook art. 192 zelf: een Kamerlid dat in een strafzaak
weigert te getuigen, wordt niet vervolgd. -/
theorem art192d_ookStrafzaak : art192d_vervolgbaar art192_lid1_onder1.plaats.artikel true = false := by decide

/-- Art. 193 onder 1°: een bevel tot overlegging van een vals stuk of vergelijkingsstuk weigeren, in een strafzaak. -/
@[artikel "193"]
def art193_onder1 : Strafbepaling := strafbaar sr!"193" 0 (gevangenisOfBoete (maand 6) .derde) 1
/-- Art. 193 onder 2°: in een andere zaak. -/
@[artikel "193"]
def art193_onder2 : Strafbepaling := strafbaar sr!"193" 0 (gevangenisOfBoete (maand 4) .tweede) 2
/-- Art. 193: welk onderdeel geldt? -/
@[artikel "193"]
def art193_toepasselijk (opzettelijkNietVoldaan wettigBevel valsOfVergelijkingsstuk strafzaak : Bool) : Option Strafbepaling :=
  (if strafzaak then art193_onder1 else art193_onder2).als (opzettelijkNietVoldaan && wettigBevel && valsOfVergelijkingsstuk)

/-- Art. 194 lid 1: de failliet die geen of onjuiste inlichtingen geeft. -/
@[artikel "194" 1]
def art194_lid1 : Strafbepaling := strafbaar sr!"194" 1 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 194 lid 2: een ander met een inlichtingenplicht in het faillissement. -/
@[artikel "194" 2]
def art194_lid2 : Strafbepaling := strafbaar sr!"194" 2 art194_lid1.straf
/-- Art. 194 lid 3: hetzelfde bij de schuldsaneringsregeling. -/
@[artikel "194" 3]
def art194_lid3 : Strafbepaling := strafbaar sr!"194" 3 art194_lid1.straf

/-- Wie inlichtingen moet geven (art. 194). -/
@[artikel "194" 1, artikel "194" 2, artikel "194" 3]
inductive Inlichtingenplichtige where
  | failliet | anderInFaillissement
  /-- De schuldenaar of een ander met een wettelijke plicht in de schuldsanering. -/
  | schuldsanering
  deriving DecidableEq, Repr

/-- Art. 194: welk lid geldt? -/
@[artikel "194" 1, artikel "194" 2, artikel "194" 3]
def art194_toepasselijk (p : Inlichtingenplichtige) (opzettelijkWeggebleven geldigeReden weigert opzettelijkOnjuistOfOnvolledig :
    Bool) : Option Strafbepaling :=
  (match p with | .failliet => art194_lid1 | .anderInFaillissement => art194_lid2 | .schuldsanering => art194_lid3).als
    ((opzettelijkWeggebleven && !geldigeReden) || weigert || opzettelijkOnjuistOfOnvolledig)

/-- Art. 194 lid 4: beroepsontzetting, alleen bij lid 1. -/
@[artikel "194" 4]
def art194_bijkomend (p : Wetsplaats) (inBeroepBegaan : Bool) : Bijkomend :=
  { beroep := inBeroepBegaan && p.artikel == sr!"194" && p.lid == 1 }

/-- **De bestuurder ontspringt de beroepsontzetting.** Lid 4 noemt alleen lid 1, de failliet zelf. Wie als bestuurder in het
faillissement van een ander zwijgt (lid 2), houdt zijn beroep. -/
theorem art194_lid4_alleenLid1 : (art194_bijkomend art194_lid1.plaats true).beroep = true ∧
    (art194_bijkomend art194_lid2.plaats true).beroep = false := by decide

/-- Art. 195: een recht uitoefenen waarvan men is ontzet. -/
@[artikel "195"]
def art195 : Strafbepaling := strafbaar sr!"195" 0 (gevangenisOfBoete (maand 6) .derde)
/-- Art. 195: hij weet van de ontzetting. -/
@[artikel "195"]
def art195_vervuld (oefentRechtUit ontzetBijRechterlijkeUitspraak weetDat : Bool) : Bool :=
  oefentRechtUit && ontzetBijRechterlijkeUitspraak && weetDat

/-- Art. 196: zich als ambtsdrager voordoen. -/
@[artikel "196"]
def art196 : Strafbepaling := strafbaar sr!"196" 0 (gevangenisOfBoete (maand 3) .tweede)
/-- Art. 196: onderscheidingstekens dragen of een ambtsdaad verrichten zonder het ambt, of tijdens een schorsing. -/
@[artikel "196"]
def art196_vervuld (opzet tekensOfAmbtsdaad bekleedtAmbt geschorst : Bool) : Bool :=
  opzet && tekensOfAmbtsdaad && (!bekleedtAmbt || geschorst)

/-! ## Art. 197–197d: vreemdelingen en mensensmokkel -/

/-- Art. 197: verblijf van een ongewenst verklaarde vreemdeling. -/
@[artikel "197"]
def art197 : Strafbepaling := strafbaar sr!"197" 0 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 197: ook bij een inreisverbod volgens art. 66a lid 7 Vreemdelingenwet 2000. -/
@[artikel "197"]
def art197_vervuld (vreemdeling verblijftInNederland weetOfErnstigVermoeden ongewenstVerklaard inreisverbodLid7 : Bool) : Bool :=
  vreemdeling && verblijftInNederland && weetOfErnstigVermoeden && (ongewenstVerklaard || inreisverbodLid7)

/-- **De straf op ongewenst verblijf verdubbelde op 17 december 2026, maar voorlopige hechtenis en verjaring bleven gelijk.** Een jaar haalt de
grens van vier jaar van art. 67 lid 1 onder a Wetboek van Strafvordering niet, en verjaart nog steeds na zes jaar. -/
theorem art197_verdubbeld : art197.gevangenis = 2 * maand 6 ∧ art197.straf.jarenOfMeer 4 = false ∧ art197.verjaring = some 6 := by decide

/-- Art. 197a lid 1: hulp bij wederrechtelijke toegang of doorreis. -/
@[artikel "197a" 1]
def art197a_lid1 : Strafbepaling := strafbaar sr!"197a" 1 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 197a lid 2: hulp uit winstbejag bij wederrechtelijk verblijf. -/
@[artikel "197a" 2]
def art197a_lid2 : Strafbepaling := strafbaar sr!"197a" 2 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 197a lid 3: in ambt of beroep. -/
@[artikel "197a" 3]
def art197a_lid3 : Strafbepaling := strafbaar sr!"197a" 3 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Art. 197a lid 4: als beroep of gewoonte, of in vereniging. -/
@[artikel "197a" 4]
def art197a_lid4 : Strafbepaling := strafbaar sr!"197a" 4 (gevangenisOfBoete (jaar 10) .vijfde)
/-- Art. 197a lid 5: zwaar letsel of te duchten levensgevaar. -/
@[artikel "197a" 5]
def art197a_lid5 : Strafbepaling := strafbaar sr!"197a" 5 (gevangenisOfBoete (jaar 15) .vijfde)
/-- Art. 197a lid 6: de dood. -/
@[artikel "197a" 6]
def art197a_lid6 : Strafbepaling := strafbaar sr!"197a" 6 (gevangenisOfBoete (jaar 18) .vijfde)

/-- Het land waarheen iemand wordt geholpen (art. 197a lid 1, 2 en 8). -/
@[artikel "197a" 1, artikel "197a" 8]
inductive Smokkelland where
  /-- Lid 8: ook Bonaire, Sint Eustatius en Saba. -/
  | nederland
  | lidstaatEU | ijslandOfNoorwegen
  /-- Partij bij het Protocol tegen de smokkel van migranten van 15 november 2000. -/
  | protocolstaat
  | ander
  deriving DecidableEq, Repr

/-- De feiten van art. 197a. -/
@[artikel "197a"]
structure Mensensmokkel where
  land : Smokkelland := .nederland
  hulpBijToegangOfDoorreis : Bool := false
  hulpBijVerblijf : Bool := false
  weetOfErnstigVermoeden : Bool := true
  winstbejag : Bool := false
  inAmbtOfBeroep : Bool := false
  beroepOfGewoonte : Bool := false
  inVereniging : Bool := false
  levensgevaar : Bool := false
  gevolg : Letselgevolg := .geen
  /-- Lid 7: oogmerk een terroristisch misdrijf voor te bereiden of gemakkelijk te maken. -/
  oogmerkVoorbereiden : Bool := false
  deriving DecidableEq, Repr

/-- Lid 1 of lid 2. Winstbejag is alleen bij hulp aan verblijf nodig. -/
@[artikel "197a" 1, artikel "197a" 2]
def Mensensmokkel.basis (m : Mensensmokkel) : Option Strafbepaling :=
  if m.land == .ander || !m.weetOfErnstigVermoeden then none
  else art197a_lid1.als m.hulpBijToegangOfDoorreis <|> art197a_lid2.als (m.hulpBijVerblijf && m.winstbejag)

/-- Lid 3 tot en met 6: de zwaarste passende omstandigheid. -/
@[artikel "197a" 3, artikel "197a" 4, artikel "197a" 5, artikel "197a" 6]
def Mensensmokkel.verzwaard (m : Mensensmokkel) (b : Strafbepaling) : Strafbepaling :=
  if m.gevolg == .dood then art197a_lid6
  else if m.gevolg == .zwaarLetsel || m.levensgevaar then art197a_lid5
  else if m.beroepOfGewoonte || m.inVereniging then art197a_lid4
  else if m.inAmbtOfBeroep then art197a_lid3
  else b

/-- Art. 197a: de straf. Lid 7 verhoogt "de op het feit gestelde gevangenisstraf"; ook die van lid 3 tot en met 6. -/
@[artikel "197a" 7]
def Mensensmokkel.toepasselijk (m : Mensensmokkel) : Option Strafbepaling :=
  m.basis.map fun b =>
    let v := m.verzwaard b
    if m.oogmerkVoorbereiden then strafbaar sr!"197a" 7 v.straf.terroristischVoorbereidend else v

/-- **Belangeloos onderdak is niet strafbaar, belangeloos over de grens helpen wel.** -/
theorem mensensmokkel_winstbejag :
    ({ hulpBijVerblijf := true } : Mensensmokkel).toepasselijk = none ∧
    ({ hulpBijToegangOfDoorreis := true } : Mensensmokkel).toepasselijk = some art197a_lid1 := by decide

/-- Het zwaarste geval van mensensmokkel: vierentwintig jaar, nog onder de grens van art. 10 lid 2. -/
example : ({ hulpBijToegangOfDoorreis := true, gevolg := .dood, oogmerkVoorbereiden := true } : Mensensmokkel).toepasselijk.map
    (·.gevangenis) = some (jaar 24) := by decide

/-- Art. 197b: een vreemdeling zonder rechtmatig verblijf laten werken. -/
@[artikel "197b"]
def art197b : Strafbepaling := strafbaar sr!"197b" 0 (gevangenisOfBoete (jaar 1) .vijfde)
/-- Art. 197c: daarvan een beroep of gewoonte maken. -/
@[artikel "197c"]
def art197c : Strafbepaling := strafbaar sr!"197c" 0 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 197b en 197c: arbeid krachtens overeenkomst of aanstelling. -/
@[artikel "197b", artikel "197c"]
def art197bc_toepasselijk (arbeidKrachtensOvereenkomst wederrechtelijkeToegangOfVerblijf weetOfErnstigVermoeden
    beroepOfGewoonte : Bool) : Option Strafbepaling :=
  (if beroepOfGewoonte then art197c else art197b).als
    (arbeidKrachtensOvereenkomst && wederrechtelijkeToegangOfVerblijf && weetOfErnstigVermoeden)

/-- Art. 197a lid 3 en 197d: ontzetting uit ambt of beroep en openbaarmaking. -/
@[artikel "197a" 3, artikel "197d"]
def art197d_bijkomend (a : Artikelnr) (inAmbtOfBeroep : Bool) : Bijkomend :=
  if inAmbtOfBeroep && srs!"197a t/m 197c".bevat a then { rechten := [.ambten], beroep := true, openbaarmaking := true } else {}

/-- Art. 197a lid 9: ontzetting van ambten, gewapende macht en het raadsmanschap bij de feiten van lid 1 en 2, ook als lid 3 tot en met 7 de straf
verhoogt. -/
@[artikel "197a" 9]
def art197a_lid9_bijkomend (m : Mensensmokkel) : Bijkomend := if m.basis.isSome then { rechten := rechten1_2_4 } else {}

/-- **Een smokkelaar kan sinds 1 januari 2026 ook buiten zijn beroep rechten verliezen.** Art. 197d raakt alleen wie in ambt of beroep handelde. -/
theorem art197a_lid9_buitenBeroep : art197d_bijkomend sr!"197a" false = {} ∧
    (art197a_lid9_bijkomend { hulpBijToegangOfDoorreis := true }).rechten = rechten1_2_4 ∧ art197a_lid9_bijkomend { hulpBijVerblijf := true } = {} := by
  decide

/-! ## Art. 198–202: beslag, zegels en bewijsstukken -/

/-- Art. 198 lid 1: goed aan beslag of gerechtelijke bewaring onttrekken. -/
@[artikel "198" 1]
def art198_lid1 : Strafbepaling := strafbaar sr!"198" 1 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 198 lid 2: in beslag genomen goed vernielen. -/
@[artikel "198" 2]
def art198_lid2 : Strafbepaling := strafbaar sr!"198" 2 art198_lid1.straf
/-- Art. 198 lid 3: de bewaarder die het pleegt, toelaat of daarbij helpt. -/
@[artikel "198" 3]
def art198_lid3 : Strafbepaling := strafbaar sr!"198" 3 art198_lid1.straf

/-- Art. 198: welk lid geldt? -/
@[artikel "198" 1, artikel "198" 2, artikel "198" 3]
def art198_toepasselijk (opzet onttrokkenOfVerborgen vernield bewaarder toegelatenOfGeholpen : Bool) : Option Strafbepaling :=
  if bewaarder then art198_lid3.als (opzet && (onttrokkenOfVerborgen || vernield || toegelatenOfGeholpen))
  else art198_lid1.als (opzet && onttrokkenOfVerborgen) <|> art198_lid2.als (opzet && vernield)

/-- Art. 199 lid 1: een ambtelijk zegel verbreken. -/
@[artikel "199" 1]
def art199_lid1 : Strafbepaling := strafbaar sr!"199" 1 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 199 lid 2: de bewaarder die het opzettelijk pleegt, toelaat of helpt. -/
@[artikel "199" 2]
def art199_lid2 : Strafbepaling := strafbaar sr!"199" 2 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 199 lid 3: door onachtzaamheid van de bewaarder. -/
@[artikel "199" 3]
def art199_lid3 : Strafbepaling := strafbaar sr!"199" 3 (hechtenisOfBoete (.maanden 1) .tweede)

/-- Art. 199: welk lid geldt? -/
@[artikel "199" 1, artikel "199" 2, artikel "199" 3]
def art199_toepasselijk (zegelVerbrokenOfVerijdeld opzet bewaarder onachtzaam : Bool) : Option Strafbepaling :=
  if bewaarder then art199_lid2.als (zegelVerbrokenOfVerijdeld && opzet) <|> art199_lid3.als (zegelVerbrokenOfVerijdeld && onachtzaam)
  else art199_lid1.als (zegelVerbrokenOfVerijdeld && opzet)

/-- **De bewaarder van een zegel krijgt meer, die van beslagen goed niet.** Art. 199 lid 2 verhoogt de straf met een jaar;
art. 198 lid 3 houdt haar gelijk. -/
theorem bewaarder_ongelijk : art199_lid2.gevangenis = art199_lid1.gevangenis + jaar 1 ∧ art198_lid3.straf = art198_lid1.straf := by
  decide

/-- Art. 200: bewijsstukken en openbare registers vernielen of wegmaken. -/
@[artikel "200" 1]
def art200 : Strafbepaling := strafbaar sr!"200" 1 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 200: ook zaken voor een internationaal gerecht dat zijn rechtsmacht aan een verdrag met het Koninkrijk ontleent
(lid 2). -/
@[artikel "200" 1, artikel "200" 2]
def art200_vervuld (opzet bewijsVoorBevoegdeMacht bewijsVoorInternationaalGerecht openbareAkteOfRegister
    vernieldOfWeggemaakt : Bool) : Bool :=
  opzet && (bewijsVoorBevoegdeMacht || bewijsVoorInternationaalGerecht || openbareAkteOfRegister) && vernieldOfWeggemaakt

/-- Art. 201: post onttrekken, openen of beschadigen. -/
@[artikel "201"]
def art201 : Strafbepaling := strafbaar sr!"201" 0 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 201: post die op het kantoor is bezorgd of in een postbus is gestoken. -/
@[artikel "201"]
def art201_vervuld (opzet postBezorgdOfInPostbus onttrokkenGeopendOfBeschadigd : Bool) : Bool :=
  opzet && postBezorgdOfInPostbus && onttrokkenGeopendOfBeschadigd

/-- Art. 202: bij braak, verbreking, inklimming, valse sleutels, een valse order of een vals kostuum kan een jaar
gevangenisstraf extra. De hechtenis van art. 199 lid 3 verandert niet, want daar is geen gevangenisstraf om te verhogen
(interpretatiekeuze; de andere lezing maakt er een jaar gevangenisstraf bij mogelijk). -/
@[artikel "202"]
def art202 (b : Strafbepaling) (braakOfListigeToegang : Bool) : Strafbepaling :=
  if braakOfListigeToegang && srs!"198 t/m 201".bevat b.plaats.artikel then b.wijzig (·.pasGevangenisstrafAan (· + jaar 1)) else b

/-- **Een vast jaar erbij telt het zwaarst bij het lichtste feit.** Inbreken om een brief te openen verdubbelt de straf. -/
example : (art202 art201 true).gevangenis = 2 * art201.gevangenis ∧ (art202 art198_lid1 true).gevangenis = jaar 5 := by decide

/-! ## Art. 203–206: krijgsdienst -/

/-- Art. 203: in vredestijd desertie uitlokken of bevorderen. -/
@[artikel "203"]
def art203 : Strafbepaling := strafbaar sr!"203" 0 (gevangenisOfBoete (maand 6) .derde)
/-- Art. 204: in vredestijd oproer of muiterij uitlokken of bevorderen. -/
@[artikel "204"]
def art204 : Strafbepaling := strafbaar sr!"204" 0 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 203 en 204: met een middel van art. 47 lid 1 onder 2°, of op een wijze van art. 48. In oorlogstijd geldt voor
desertie art. 104. -/
@[artikel "203", artikel "204"]
def art203_204_toepasselijk (vredestijd opzet : Bool) (middel : Option Uitlokkingsmiddel) (medeplichtigheidswijze
    desertie muiterij : Bool) : Option Strafbepaling :=
  let gedraging := vredestijd && opzet && (middel.isSome || medeplichtigheidswijze)
  art204.als (gedraging && muiterij) <|> art203.als (gedraging && desertie)

/-- Art. 205 lid 1: ronselen voor vreemde krijgsdienst of gewapende strijd. -/
@[artikel "205" 1]
def art205_lid1 : Strafbepaling := strafbaar sr!"205" 1 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 205 lid 3: de strijd houdt een terroristisch misdrijf in: een derde hoger. -/
@[artikel "205" 3]
def art205_lid3 : Strafbepaling := strafbaar sr!"205" 3 art205_lid1.straf.terroristischVoorbereidend

/-- Art. 205: welk lid geldt? -/
@[artikel "205" 1, artikel "205" 3]
def art205_toepasselijk (werft toestemmingKoning strijdIsTerroristischMisdrijf : Bool) : Option Strafbepaling :=
  (if strijdIsTerroristischMisdrijf then art205_lid3 else art205_lid1).als (werft && !toestemmingKoning)

/-- Art. 205 lid 2: beroepsontzetting. -/
@[artikel "205" 2]
def art205_bijkomend (inBeroepBegaan : Bool) : Bijkomend := { beroep := inBeroepBegaan }

/-- **Ronselen voor terrorisme is lichter dan zelf trainen.** Vijf jaar en vier maanden tegen acht jaar (art. 134a). -/
theorem art205_lichterDan134a : art205_lid3.gevangenis = jaar 5 + maand 4 ∧ art205_lid3.gevangenis < art134a.gevangenis := by
  decide

/-- Art. 206 lid 1: zich of een ander ongeschikt maken voor de krijgsdienst of burgerdienstplicht. -/
@[artikel "206" 1]
def art206_lid1 : Strafbepaling := strafbaar sr!"206" 1 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 206 lid 2: een ander is daardoor gestorven. -/
@[artikel "206" 2]
def art206_lid2 : Strafbepaling := strafbaar sr!"206" 2 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 206: welk lid geldt? -/
@[artikel "206" 1, artikel "206" 2]
def art206_toepasselijk (opzet zichzelfOngeschikt anderOpVerzoekOngeschikt dood : Bool) : Option Strafbepaling :=
  if opzet && anderOpVerzoekOngeschikt then some (if dood then art206_lid2 else art206_lid1)
  else art206_lid1.als (opzet && zichzelfOngeschikt)

/-! ## Titel IX: meineed -/

/-- Art. 207 lid 1: een valse verklaring onder ede. -/
@[artikel "207" 1]
def art207_lid1 : Strafbepaling := strafbaar sr!"207" 1 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 207 lid 2: in een strafzaak, ten nadele van de verdachte. -/
@[artikel "207" 2]
def art207_lid2 : Strafbepaling := strafbaar sr!"207" 2 (gevangenisOfBoete (jaar 9) .vijfde)
/-- Art. 207a: voor een internationaal gerecht. -/
@[artikel "207a" 1]
def art207a : Strafbepaling := strafbaar sr!"207a" 1 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 207b: per videoconferentie voor een buitenlandse rechterlijke autoriteit. -/
@[artikel "207b" 1]
def art207b : Strafbepaling := strafbaar sr!"207b" 1 (gevangenisOfBoete (jaar 6) .vierde)

/-- Voor wie de verklaring is afgelegd. -/
@[artikel "207", artikel "207a", artikel "207b"]
inductive Verklaringsplaats where
  /-- Art. 207: een wettelijk voorschrift vordert de eed of verbindt er rechtsgevolgen aan. -/
  | nederlandsVoorschrift
  /-- Art. 207a: door of krachtens een verdrag van het Koninkrijk, voor een internationaal gerecht. -/
  | internationaalGerecht
  /-- Art. 207b: in Nederland per videoconferentie, voor een autoriteit van een andere staat. -/
  | videoconferentie
  deriving DecidableEq, Repr

/-- Een valse verklaring. -/
@[artikel "207"]
structure ValseVerklaring where
  plaats : Verklaringsplaats := .nederlandsVoorschrift
  opzettelijkVals : Bool
  /-- Onder ede, of onder de belofte of bevestiging die daarvoor in de plaats treedt (art. 207 lid 3). -/
  eedBelofteOfBevestiging : Bool
  /-- Afgelegd door een bijzonder gemachtigde. -/
  doorGemachtigde : Bool := false
  schriftelijk : Bool := false
  inStrafzaakTenNadeleVanVerdachte : Bool := false
  deriving DecidableEq, Repr

/-- Art. 207–207b: welke bepaling geldt? De strafverhoging van art. 207 lid 2 geldt ook bij de andere twee. Via een
videoconferentie telt alleen een mondelinge, persoonlijke verklaring. -/
@[artikel "207" 1, artikel "207" 2, artikel "207" 3, artikel "207a" 1, artikel "207a" 2, artikel "207b" 1, artikel "207b" 2]
def ValseVerklaring.toepasselijk (v : ValseVerklaring) : Option Strafbepaling :=
  let basis := match v.plaats with | .nederlandsVoorschrift => art207_lid1 | .internationaalGerecht => art207a | .videoconferentie => art207b
  (if v.inStrafzaakTenNadeleVanVerdachte then { basis with straf := art207_lid2.straf } else basis).als
    (v.opzettelijkVals && v.eedBelofteOfBevestiging && (v.plaats != .videoconferentie || (!v.doorGemachtigde && !v.schriftelijk)))

/-- Art. 207 lid 4: de bijkomende straffen, ook bij art. 207a en 207b. -/
@[artikel "207" 4, artikel "207a" 2, artikel "207b" 2]
def meineed_bijkomend : Bijkomend := { rechten := rechten1_2_4 }

/-- Art. 207b lid 3: vervolging alleen op klacht van de buitenlandse autoriteit; de termijn van art. 66 geldt daarvoor niet. -/
@[artikel "207b" 3]
def art207b_vervolgbaar (klachtVanAutoriteit : Bool) : Bool := klachtVanAutoriteit

/-- **Meineed ten gunste van de verdachte is lichter dan meineed te zijnen nadele.** Zes jaar tegen negen. -/
theorem meineed_richting (p : Verklaringsplaats) :
    ({ plaats := p, opzettelijkVals := true, eedBelofteOfBevestiging := true } : ValseVerklaring).toepasselijk.map (·.gevangenis) =
      some (jaar 6) ∧
    ({ plaats := p, opzettelijkVals := true, eedBelofteOfBevestiging := true, inStrafzaakTenNadeleVanVerdachte := true } :
      ValseVerklaring).toepasselijk.map (·.gevangenis) = some (jaar 9) := by cases p <;> decide

/-- **Liegen voor een internationaal gerecht kost een lagere boete dan liegen voor de kantonrechter.** Art. 207 lid 1 ging op 1 januari 2026 naar
de vijfde categorie, art. 207a en 207b bleven op de vierde. De celstraf is gelijk. Daardoor kan bij de internationale meineed ook het criminele
vermogen niet ruim worden ontnomen (art. 36e lid 3). -/
theorem meineed_boete : art207_lid1.gevangenis = art207a.gevangenis ∧ art207a.maxima.geldboete < art207_lid1.maxima.geldboete ∧
    art207a.straf = art207b.straf ∧ art36e_mogelijk true true .misdrijf art207_lid1.straf (.aannemelijk true) = true ∧
    art36e_mogelijk true true .misdrijf art207a.straf (.aannemelijk true) = false := by decide

/-- De strafbepalingen van titel VIII. -/
def titelVIII : List Strafbepaling :=
  [art177_lid1, art177_lid2, art178_lid1, art178_lid2, art179, art180, art181_onder1, art181_onder2, art181_onder3,
   art182_lid1, art182_lid2_onder1, art182_lid2_onder2, art182_lid2_onder3, art184, art184a_lid1, art184a_lid2, art185,
   art186, art187, art188, art189_lid1, art189_lid2, art189a_lid1, art189a_lid2, art189a_lid3, art190, art191, art192_lid1_onder1, art192_lid1_onder2, art192_lid2,
   art192a, art192b, art192c, art193_onder1, art193_onder2, art194_lid1, art194_lid2, art194_lid3, art195, art196, art197,
   art197a_lid1, art197a_lid2, art197a_lid3, art197a_lid4, art197a_lid5, art197a_lid6, art197b, art197c, art198_lid1,
   art198_lid2, art198_lid3, art199_lid1, art199_lid2, art199_lid3, art200, art201, art203, art204, art205_lid1,
   art205_lid3, art206_lid1, art206_lid2]

/-- De strafbepalingen van titel IX. -/
def titelIX : List Strafbepaling := [art207_lid1, art207_lid2, art207a, art207b]

vereist BurgerlijkWetboek art "2:20" lid 5 voor art184a_toepasselijk omdat "lid 2: het bevel van de rechter"
vereist Vreemdelingenwet2000 art "66a" lid 7 voor art197_vervuld omdat "het inreisverbod"

end Wetgeving.WetboekVanStrafrecht
