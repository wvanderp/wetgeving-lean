import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Strafuitsluiting
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Gemeengevaar

/-!
# Wetboek van Strafrecht, Boek 2, titel XIX–XXI: leven, zwangerschap, mishandeling en schuld (art. 287–309)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

"Van het leven beroven" omvat het doden van een levensvatbare vrucht (art. 82a, `art82a_levenBerooft`). Wat zwaar
lichamelijk letsel is, staat in art. 82 (`Letsel.zwaar`).
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 287–292: doodslag en moord -/

/-- Art. 287: doodslag. -/
@[artikel "287"]
def art287 : Strafbepaling := strafbaar sr!"287" 0 (gevangenisOfBoete (jaar 25) .vijfde)
/-- Art. 288: doodslag rond een ander strafbaar feit. -/
@[artikel "288"]
def art288 : Strafbepaling := strafbaar sr!"288" 0 levenslangOfBoete
/-- Art. 288a: doodslag met een terroristisch oogmerk. -/
@[artikel "288a"]
def art288a : Strafbepaling := strafbaar sr!"288a" 0 levenslangOfBoete
/-- Art. 289: moord. -/
@[artikel "289"]
def art289 : Strafbepaling := strafbaar sr!"289" 0 levenslangOfBoete
/-- Art. 289a lid 1: samenspanning tot moord met terroristisch oogmerk of tot art. 288a. -/
@[artikel "289a" 1]
def art289a_lid1 : Strafbepaling := strafbaar sr!"289a" 1 (gevangenisOfBoete (jaar 10) .vijfde)
/-- Art. 289a lid 2: de voorbereidingshandelingen van art. 96 lid 2. -/
@[artikel "289a" 2]
def art289a_lid2 : Strafbepaling := strafbaar sr!"289a" 2 art289a_lid1.straf
/-- Art. 290: kinderdoodslag. -/
@[artikel "290"]
def art290 : Strafbepaling := strafbaar sr!"290" 0 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 291: kindermoord. -/
@[artikel "291"]
def art291 : Strafbepaling := strafbaar sr!"291" 0 (gevangenisOfBoete (jaar 9) .vijfde)

/-- De moeder die uit vrees voor ontdekking van haar bevalling haar kind bij of kort na de geboorte doodt. -/
@[artikel "290", artikel "291"]
inductive Moedervrees where
  | geen
  /-- Art. 290: onder de werking van de vrees voor ontdekking van haar bevalling. -/
  | bijBevalling
  /-- Art. 291: ter uitvoering van een besluit dat zij al voor de bevalling uit die vrees nam. -/
  | voorafBesloten
  deriving DecidableEq, Repr

/-- Een opzettelijke levensberoving. -/
@[artikel "287", artikel "288", artikel "289"]
structure Levensberoving where
  opzet : Bool := true
  voorbedachtenRade : Bool := false
  /-- Art. 288: gevolgd, vergezeld of voorafgegaan van een strafbaar feit, met het oogmerk dat feit voor te bereiden of
  gemakkelijk te maken, of bij betrapping straffeloosheid of het bezit van de buit te verzekeren. -/
  metAnderFeit : Bool := false
  oogmerk : Oogmerk := {}
  moeder : Moedervrees := .geen
  deriving DecidableEq, Repr

/-- Art. 287–291: welke bepaling geldt voor de dader zelf? -/
@[artikel "287", artikel "288", artikel "288a", artikel "289", artikel "290", artikel "291"]
def Levensberoving.toepasselijk (l : Levensberoving) : Option Strafbepaling :=
  (match l.moeder with
    | .bijBevalling => art290
    | .voorafBesloten => art291
    | .geen => if l.voorbedachtenRade then art289 else if l.oogmerk.terroristisch then art288a
        else if l.metAnderFeit then art288 else art287).als l.opzet

/-- Art. 292: voor anderen die aan kinderdoodslag of kindermoord deelnemen, geldt het feit als doodslag of moord. -/
@[artikel "292"]
def Levensberoving.voorDeelnemer (l : Levensberoving) : Option Strafbepaling :=
  match l.moeder with
  | .bijBevalling => art287.als l.opzet
  | .voorafBesloten => art289.als l.opzet
  | .geen => l.toepasselijk

/-- **Wie de moeder helpt, riskeert meer dan de moeder zelf.** Een medeplichtige aan kindermoord valt onder moord: twintig jaar
(art. 49), tegen negen voor de moeder. -/
theorem art292_medeplichtigeZwaarder :
    let l : Levensberoving := { moeder := .voorafBesloten }
    l.toepasselijk.map (·.gevangenis) = some (jaar 9) ∧ l.voorDeelnemer.map (·.gevangenis * 2 / 3) = some (jaar 20) := by decide

/-- **Doodslag en moord liggen dicht bij elkaar.** Doodslag heeft het hoogste tijdelijke maximum dat art. 10 lid 2 toelaat; bij
herhaling of schending van een ambtsplicht (art. 43a en 44) komt het op dertig jaar, gelijk aan de langste tijdelijke straf
voor moord. Het verschil is dan alleen levenslang. -/
theorem doodslag_naastMoord : art287.gevangenis = art10_lid2_maximum ∧
    (art43a_straf art287.straf true).gevangenisstraf = some (.tijdelijk art289.gevangenis) := by decide

/-! ## Art. 293–295a: euthanasie, zelfdoding en bijkomende straffen -/

/-- Art. 293 lid 1: levensbeëindiging op verzoek. -/
@[artikel "293" 1]
def art293 : Strafbepaling := strafbaar sr!"293" 1 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Art. 294 lid 1: aanzetten tot zelfdoding. -/
@[artikel "294" 1]
def art294_lid1 : Strafbepaling := strafbaar sr!"294" 1 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 294 lid 2: hulp bij zelfdoding. -/
@[artikel "294" 2]
def art294_lid2 : Strafbepaling := strafbaar sr!"294" 2 (gevangenisOfBoete (jaar 3) .vierde)

/-- Art. 293 lid 2: de uitzondering voor de arts die aan de zorgvuldigheidseisen voldoet (art. 2 Wet toetsing
levensbeëindiging op verzoek en hulp bij zelfdoding) en het aan de gemeentelijke lijkschouwer meldt (art. 7 lid 2 Wet op de
lijkbezorging). -/
@[artikel "293" 2]
structure Euthanasiezorg where
  arts : Bool := false
  zorgvuldigheidseisen : Bool := false
  gemeldBijLijkschouwer : Bool := false
  deriving DecidableEq, Repr

/-- Art. 293 lid 2: is het feit niet strafbaar? -/
@[artikel "293" 2]
def Euthanasiezorg.straffeloos (e : Euthanasiezorg) : Bool := e.arts && e.zorgvuldigheidseisen && e.gemeldBijLijkschouwer

/-- Art. 293: is de levensbeëindiging op uitdrukkelijk en ernstig verlangen strafbaar? -/
@[artikel "293" 1, artikel "293" 2]
def art293_toepasselijk (opzet uitdrukkelijkEnErnstigVerlangen : Bool) (e : Euthanasiezorg) : Option Strafbepaling :=
  art293.als (opzet && uitdrukkelijkEnErnstigVerlangen && !e.straffeloos)

/-- Art. 294: aanzetten tot en hulp bij zelfdoding, alleen als de zelfdoding volgt. De uitzondering voor de arts geldt alleen bij
hulp. -/
@[artikel "294" 1, artikel "294" 2]
def art294_toepasselijk (opzet aangezet geholpen zelfdodingGevolgd : Bool) (e : Euthanasiezorg) : Option Strafbepaling :=
  art294_lid1.als (opzet && aangezet && zelfdodingGevolgd) <|>
    art294_lid2.als (opzet && geholpen && zelfdodingGevolgd && !e.straffeloos)

/-- **Een zorgvuldige arts die niet meldt, blijft strafbaar met twaalf jaar.** De melding is een voorwaarde en geen formaliteit.
Zonder het verzoek van de patiënt geldt de uitzondering nooit; dan is het doodslag of moord. -/
theorem euthanasie_melding :
    (art293_toepasselijk true true { arts := true, zorgvuldigheidseisen := true }).map (·.gevangenis) = some (jaar 12) ∧
    art293_toepasselijk true true { arts := true, zorgvuldigheidseisen := true, gemeldBijLijkschouwer := true } = none := by
  decide

/-- Art. 295 en 295a: de bijkomende straffen. "Doodslag" en "moord" zijn gelezen als art. 287 tot en met 289; art. 290 en 291
heten kinderdoodslag en kindermoord. Daarnaast art. 293 lid 1 en 296. -/
@[artikel "295" 1, artikel "295" 2, artikel "295a"]
def art295_bijkomend (p : Wetsplaats) (o : Oogmerk) (inBeroepBegaan : Bool) : Bijkomend where
  rechten := (if srs!"287 t/m 289, 293, 296".bevat p.artikel then rechten1_2_4 else []) ++
    (if srs!"288a, 289a".bevat p.artikel || (p.artikel == sr!"289" && o.terroristisch) then [.kiesrecht] else [])
  beroep := inBeroepBegaan && srs!"287 t/m 289".bevat p.artikel

/-- **Een moordenaar houdt het kiesrecht, een terrorist niet.** Zonder terroristisch oogmerk noemt art. 295 alleen de ambten, de
gewapende macht en het raadsmanschap. -/
theorem moord_kiesrecht : (art295_bijkomend art289.plaats {} false).rechten.contains .kiesrecht = false ∧
    (art295_bijkomend art289.plaats { vreesAanjagen := true } false).rechten.contains .kiesrecht = true := by decide

/-! ## Titel XIXA: afbreking van zwangerschap -/

/-- Art. 296 lid 1: een behandeling die een zwangerschap kan afbreken. -/
@[artikel "296" 1]
def art296_lid1 : Strafbepaling := strafbaar sr!"296" 1 (gevangenisOfBoete (jaar 4 + maand 6) .vierde)
/-- Art. 296 lid 2: de vrouw is daardoor gestorven. -/
@[artikel "296" 2]
def art296_lid2 : Strafbepaling := strafbaar sr!"296" 2 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 296 lid 3: zonder toestemming van de vrouw. -/
@[artikel "296" 3]
def art296_lid3 : Strafbepaling := strafbaar sr!"296" 3 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Art. 296 lid 4: zonder toestemming, en de vrouw is gestorven. -/
@[artikel "296" 4]
def art296_lid4 : Strafbepaling := strafbaar sr!"296" 4 (gevangenisOfBoete (jaar 15) .vijfde)

/-- Wie de zwangerschap afbreekt (art. 296 lid 5). -/
@[artikel "296" 5]
inductive Behandelaar where
  /-- a: een arts in een ziekenhuis of kliniek waar dat volgens de Wet afbreking zwangerschap mag. -/
  | artsInInstelling
  /-- b: een huisarts, volgens die wet; alleen met medicijnen. -/
  | huisarts (medicamenteus : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 296 lid 5: mag deze behandelaar het? -/
@[artikel "296" 5]
def Behandelaar.bevoegd : Behandelaar → Bool
  | .artsInInstelling => true
  | .huisarts m => m
  | .ander => false

/-- Art. 296: welk lid geldt? Lid 5 maakt alleen "het in het eerste lid bedoelde feit" straffeloos voor een bevoegde behandelaar. Zonder toestemming (lid 3 en 4) werkt dat
niet. Interpretatiekeuze: sterft de vrouw bij een toegestane behandeling met toestemming, dan is er geen feit van lid 1
meer waarop lid 2 kan voortbouwen; de letterlijke andere lezing laat lid 2 staan. -/
@[artikel "296" 1, artikel "296" 2, artikel "296" 3, artikel "296" 4, artikel "296" 5]
def art296_toepasselijk (behandeling weetOfMoetVermoeden toestemming vrouwGestorven : Bool) (door : Behandelaar) :
    Option Strafbepaling :=
  if !(behandeling && weetOfMoetVermoeden) then none
  else if toestemming then (if vrouwGestorven then art296_lid2 else art296_lid1).als (!door.bevoegd)
  else some (if vrouwGestorven then art296_lid4 else art296_lid3)

/-- **De bevoegdheid van de arts vervangt nooit de toestemming.** -/
theorem art296_toestemming (d : Bool) (door : Behandelaar) : (art296_toepasselijk true true false d door).isSome = true := by cases d <;> rfl

/-- **Sinds 1 januari 2025 mag de huisarts de abortuspil geven, maar niet zelf ingrijpen.** -/
theorem art296_huisarts (m : Bool) : (art296_toepasselijk true true true false (.huisarts m)).isSome = !m := by cases m <;> decide

/-- De strafbepalingen van titel XIX. -/
def titelXIX : List Strafbepaling :=
  [art287, art288, art288a, art289, art289a_lid1, art289a_lid2, art290, art291, art293, art294_lid1, art294_lid2]

/-- De strafbepalingen van titel XIXA. -/
def titelXIXA : List Strafbepaling := [art296_lid1, art296_lid2, art296_lid3, art296_lid4]

/-! ## Titel XX: mishandeling -/

/-- Art. 300 lid 1: mishandeling. -/
@[artikel "300" 1]
def art300_lid1 : Strafbepaling := strafbaar sr!"300" 1 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 300 lid 2: met zwaar letsel als gevolg. -/
@[artikel "300" 2]
def art300_lid2 : Strafbepaling := strafbaar sr!"300" 2 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 300 lid 3: met de dood als gevolg. -/
@[artikel "300" 3]
def art300_lid3 : Strafbepaling := strafbaar sr!"300" 3 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 301 lid 1: mishandeling met voorbedachten rade. -/
@[artikel "301" 1]
def art301_lid1 : Strafbepaling := strafbaar sr!"301" 1 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 301 lid 2: met zwaar letsel als gevolg. -/
@[artikel "301" 2]
def art301_lid2 : Strafbepaling := strafbaar sr!"301" 2 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 301 lid 3: met de dood als gevolg. -/
@[artikel "301" 3]
def art301_lid3 : Strafbepaling := strafbaar sr!"301" 3 (gevangenisOfBoete (jaar 9) .vijfde)
/-- Art. 302 lid 1: zware mishandeling. -/
@[artikel "302" 1]
def art302_lid1 : Strafbepaling := strafbaar sr!"302" 1 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Art. 302 lid 2: met de dood als gevolg. -/
@[artikel "302" 2]
def art302_lid2 : Strafbepaling := strafbaar sr!"302" 2 (gevangenisOfBoete (jaar 10) .vijfde)
/-- Art. 303 lid 1: zware mishandeling met voorbedachten rade. -/
@[artikel "303" 1]
def art303_lid1 : Strafbepaling := strafbaar sr!"303" 1 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Art. 303 lid 2: met de dood als gevolg. -/
@[artikel "303" 2]
def art303_lid2 : Strafbepaling := strafbaar sr!"303" 2 (gevangenisOfBoete (jaar 15) .vijfde)

/-- Een mishandeling. -/
@[artikel "300", artikel "301", artikel "302", artikel "303"]
structure Mishandeling where
  /-- Mishandeling, of opzettelijke benadeling van de gezondheid (art. 300 lid 4). -/
  mishandelingOfGezondheidBenadeeld : Bool := true
  /-- Art. 302: de opzet was op zwaar lichamelijk letsel gericht. -/
  opzetZwaarLetsel : Bool := false
  voorbedachtenRade : Bool := false
  gevolg : Letselgevolg := .geen
  deriving DecidableEq, Repr

/-- Art. 300–303: welke bepaling geldt? Zware mishandeling is er pas als het zware letsel is toegebracht, of de dood volgt;
anders is het hoogstens een poging daartoe. -/
@[artikel "300" 1, artikel "300" 2, artikel "300" 3, artikel "300" 4, artikel "301" 1, artikel "301" 2, artikel "301" 3,
  artikel "302" 1, artikel "302" 2, artikel "303" 1, artikel "303" 2]
def Mishandeling.toepasselijk (m : Mishandeling) : Option Strafbepaling :=
  (match m.gevolg with
    | .dood => if m.opzetZwaarLetsel then (if m.voorbedachtenRade then art303_lid2 else art302_lid2)
        else if m.voorbedachtenRade then art301_lid3 else art300_lid3
    | .zwaarLetsel => if m.opzetZwaarLetsel then (if m.voorbedachtenRade then art303_lid1 else art302_lid1)
        else if m.voorbedachtenRade then art301_lid2 else art300_lid2
    | _ => if m.voorbedachtenRade then art301_lid1 else art300_lid1).als m.mishandelingOfGezondheidBenadeeld

/-- Art. 300 lid 5: poging tot "dit misdrijf" is niet strafbaar. Dat geldt voor art. 300; mishandeling met voorbedachten rade
staat in een eigen artikel, en poging daartoe is dus wel strafbaar. -/
@[artikel "300" 5]
def mishandeling_pogingStrafbaar (b : Strafbepaling) : Bool := b.plaats.artikel != sr!"300"

/-- **Voorbedachte raad telt bij de dood steeds minder.** Bij mishandeling met dodelijke afloop maakt zij de straf anderhalf keer
zo hoog, bij zware mishandeling ook; bij gewone mishandeling zonder gevolg een derde. Van opzet op zwaar letsel naar opzet
op de dood is de sprong het grootst: van tien naar vijfentwintig jaar. -/
theorem mishandeling_verhoudingen : 2 * art301_lid3.gevangenis = 3 * art300_lid3.gevangenis ∧
    2 * art303_lid2.gevangenis = 3 * art302_lid2.gevangenis ∧ 3 * art301_lid1.gevangenis = 4 * art300_lid1.gevangenis ∧
    2 * art287.gevangenis = 5 * art302_lid2.gevangenis := by decide

/-- De gronden om de straf op mishandeling met een derde te verhogen (art. 304 lid 1). -/
@[artikel "304" 1, artikel "304" 2]
structure Mishandelingsverzwaring where
  /-- 1°: moeder, vader in familierechtelijke betrekking, echtgenoot, levensgezel, kind, of een toevertrouwde minderjarige. -/
  naaste : Bool := false
  /-- 2°: stelselmatig tegen een minderjarige. -/
  stelselmatigTegenMinderjarige : Bool := false
  /-- 3°: een ambtenaar, ook van een toegelaten vreemde dienst (lid 2), tijdens of wegens zijn rechtmatige bediening. -/
  ambtenaar : Bool := false
  /-- 4°: door toediening van schadelijke stoffen. -/
  schadelijkeStoffen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 304: de straf op mishandeling na verzwaring. -/
@[artikel "304" 1, artikel "304" 2]
def Mishandelingsverzwaring.toepassen (v : Mishandelingsverzwaring) (b : Strafbepaling) : Strafbepaling :=
  b.derdeHogerAls ((v.naaste || v.stelselmatigTegenMinderjarige || v.ambtenaar || v.schadelijkeStoffen) &&
    srs!"300 t/m 303".bevat b.plaats.artikel)

/-- **Een politieagent ernstig verwonden kan bij voorbedachte raad zwaarder zijn dan bij dodelijke afloop zonder die band.**
Zestien jaar tegen vijftien. -/
example : (({ ambtenaar := true } : Mishandelingsverzwaring).toepassen art303_lid1).gevangenis = jaar 16 ∧
    art303_lid2.gevangenis = jaar 15 := by decide

/-- Art. 304a: de straf bij een terroristisch oogmerk, voor art. 302 en 303. -/
@[artikel "304a"]
def art304a (b : Strafbepaling) (o : Oogmerk) : Option Strafbepaling :=
  (strafbaar sr!"304a" 0 b.straf.terroristischVerzwaard).als (o.terroristisch && srs!"302, 303".bevat b.plaats.artikel)

/-- Art. 304b lid 1: samenspanning tot art. 303 met terroristisch oogmerk. -/
@[artikel "304b" 1]
def art304b_lid1 : Strafbepaling := strafbaar sr!"304b" 1 (gevangenisOfBoete (jaar 10) .vijfde)
/-- Art. 304b lid 2: de voorbereidingshandelingen van art. 96 lid 2. -/
@[artikel "304b" 2]
def art304b_lid2 : Strafbepaling := strafbaar sr!"304b" 2 art304b_lid1.straf

/-- Art. 304c en 305: de bijkomende straffen van titel XX. -/
@[artikel "304c", artikel "305" 1, artikel "305" 2]
def titelXX_bijkomend (a : Artikelnr) (terroristisch inBeroepBegaan : Bool) : Bijkomend where
  rechten := (if srs!"301, 303".bevat a then rechten1_2_4 else []) ++
    (if (terroristisch && srs!"302, 303".bevat a) || a == sr!"304b" then [.kiesrecht] else [])
  beroep := inBeroepBegaan && srs!"301 t/m 303".bevat a

/-- **Voor zware mishandeling ontbreekt de ontzetting die voor geplande lichte mishandeling wel bestaat.** Art. 305 lid 1 noemt
art. 301 (vier jaar) en 303, maar niet art. 302 (acht jaar). -/
theorem art305_zonder302 : (titelXX_bijkomend sr!"302" false false).rechten = [] ∧
    (titelXX_bijkomend sr!"301" false false).rechten = rechten1_2_4 ∧ art301_lid1.gevangenis < art302_lid1.gevangenis := by
  decide

/-- Art. 306 onder 1°: een vechterij met alleen zwaar letsel als gevolg. -/
@[artikel "306"]
def art306_onder1 : Strafbepaling := strafbaar sr!"306" 0 (gevangenisOfBoete (jaar 2) .vierde) 1
/-- Art. 306 onder 2°: een vechterij met dodelijke afloop. -/
@[artikel "306"]
def art306_onder2 : Strafbepaling := strafbaar sr!"306" 0 (gevangenisOfBoete (jaar 3) .vierde) 2
/-- Art. 306: opzettelijke deelneming aan een aanval of vechterij van meer personen. Wie het letsel toebracht, hoeft niet vast
te staan; eigen feiten komen er apart bij. -/
@[artikel "306"]
def art306_toepasselijk (opzettelijkDeelgenomen meerderePersonen : Bool) (gevolgVanVechterij : Letselgevolg) :
    Option Strafbepaling :=
  if opzettelijkDeelgenomen && meerderePersonen then match gevolgVanVechterij with
    | .dood => some art306_onder2 | .zwaarLetsel => some art306_onder1 | _ => none
  else none

/-- Art. 306a: een dier ophitsen tegen een mens of een ander dier. -/
@[artikel "306a"]
def art306a : Strafbepaling := strafbaar sr!"306a" 0 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 306a: gevolgen zijn niet nodig. -/
@[artikel "306a"]
def art306a_vervuld (aangehitst opMensOfDier : Bool) : Bool := aangehitst && opMensOfDier

/-- De strafbepalingen van titel XX. -/
def titelXX : List Strafbepaling :=
  [art300_lid1, art300_lid2, art300_lid3, art301_lid1, art301_lid2, art301_lid3, art302_lid1, art302_lid2, art303_lid1,
   art303_lid2, art304b_lid1, art304b_lid2, art306_onder1, art306_onder2, art306a]

/-! ## Titel XXI: dood en letsel door schuld -/

/-- Art. 307 lid 1: dood door schuld. -/
@[artikel "307" 1]
def art307_lid1 : Strafbepaling := strafbaar sr!"307" 1 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 307 lid 2: door roekeloosheid. -/
@[artikel "307" 2]
def art307_lid2 : Strafbepaling := strafbaar sr!"307" 2 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 308 lid 1: letsel door schuld. -/
@[artikel "308" 1]
def art308_lid1 : Strafbepaling := strafbaar sr!"308" 1 (gevangenisOfBoete (jaar 1) .vierde)
/-- Art. 308 lid 2: door roekeloosheid. -/
@[artikel "308" 2]
def art308_lid2 : Strafbepaling := strafbaar sr!"308" 2 (gevangenisOfBoete (jaar 2) .vierde)

/-- Dood of letsel door schuld. -/
@[artikel "307", artikel "308", artikel "309"]
structure Schuldfeit where
  schuld : Bool := true
  roekeloos : Bool := false
  gevolg : Letselgevolg
  /-- Art. 308: letsel dat tijdelijke ziekte geeft, of verhindering in ambt of beroep. -/
  ziekteOfVerhindering : Bool := false
  /-- Art. 309: in de uitoefening van ambt of beroep. -/
  inAmbtOfBeroep : Bool := false
  deriving DecidableEq, Repr

/-- Art. 307–309: welke bepaling geldt? -/
@[artikel "307" 1, artikel "307" 2, artikel "308" 1, artikel "308" 2, artikel "309"]
def Schuldfeit.toepasselijk (s : Schuldfeit) : Option Strafbepaling :=
  let basis := match s.gevolg with
    | .dood => some (if s.roekeloos then art307_lid2 else art307_lid1)
    | .zwaarLetsel => some (if s.roekeloos then art308_lid2 else art308_lid1)
    | .letsel => (if s.roekeloos then art308_lid2 else art308_lid1).als s.ziekteOfVerhindering
    | .geen => none
  if s.schuld then basis.map (·.derdeHogerAls s.inAmbtOfBeroep) else none

/-- Art. 309: ontzetting uit het beroep en openbaarmaking. -/
@[artikel "309"]
def art309_bijkomend (inAmbtOfBeroep : Bool) : Bijkomend := { beroep := inAmbtOfBeroep, openbaarmaking := inAmbtOfBeroep }

/-- De strafbepalingen van titel XXI. -/
def titelXXI : List Strafbepaling := [art307_lid1, art307_lid2, art308_lid1, art308_lid2]

/-- **Roekeloosheid en beroep tellen niet bij brand.** Op dood door schuld bij brand, een stroomstoring of een ongeval op het
spoor (titel VII) staat twee jaar, net als op gewone dood door schuld. Maar titel VII kent geen verdubbeling bij
roekeloosheid en geen derde erbij voor wie in zijn beroep handelt; daardoor is de algemene bepaling dan de zwaarste, tot vijf
jaar en vier maanden. -/
theorem schuld_algemeenZwaarder :
    [art158_onder3, art161ter_onder3, art161septies_onder3, art163_onder2, art165_lid2, art167_onder3, art169_onder2,
      art171_onder3, art175_lid2].all (·.straf == art307_lid1.straf) = true ∧
    ({ gevolg := .dood, roekeloos := true, inAmbtOfBeroep := true } : Schuldfeit).toepasselijk.map (·.gevangenis) =
      some (jaar 5 + maand 4) := by decide

vereist WetToetsingLevensbeeindiging art "2" voor Euthanasiezorg.straffeloos omdat "de zorgvuldigheidseisen"
vereist WetOpDeLijkbezorging art "7" lid 2 voor Euthanasiezorg.straffeloos omdat "de mededeling aan de gemeentelijke lijkschouwer"

end Wetgeving.WetboekVanStrafrecht
