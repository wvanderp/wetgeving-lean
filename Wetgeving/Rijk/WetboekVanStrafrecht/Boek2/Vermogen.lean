import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Strafbepaling

/-!
# Wetboek van Strafrecht, Boek 2, titel XXII–XXVI: diefstal, afpersing, verduistering, bedrog en faillissement (art. 310–349)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

Art. 335 en 346 staan niet (meer) in de tekst.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Titel XXII: diefstal en stroperij -/

/-- Art. 310: diefstal. -/
@[artikel "310"]
def art310 : Strafbepaling := strafbaar sr!"310" 0 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 311 lid 1: gekwalificeerde diefstal, met het onderdeel. -/
@[artikel "311" 1]
def art311_lid1 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"311" 1 (gevangenisOfBoete (jaar 6) .vijfde) onderdeel
/-- Art. 311 lid 2: in een woning, en samen of met braak of list. -/
@[artikel "311" 2]
def art311_lid2 : Strafbepaling := strafbaar sr!"311" 2 (gevangenisOfBoete (jaar 9) .vijfde)
/-- Art. 312 lid 1: diefstal met geweld. -/
@[artikel "312" 1]
def art312_lid1 : Strafbepaling := strafbaar sr!"312" 1 (gevangenisOfBoete (jaar 9) .vijfde)
/-- Art. 312 lid 2: met een van vijf omstandigheden. -/
@[artikel "312" 2]
def art312_lid2 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"312" 2 (gevangenisOfBoete (jaar 12) .vijfde) onderdeel
/-- Art. 312 lid 3: met de dood als gevolg. -/
@[artikel "312" 3]
def art312_lid3 : Strafbepaling := strafbaar sr!"312" 3 (gevangenisOfBoete (jaar 15) .vijfde)

/-- De omstandigheden van art. 311 en 312. -/
@[artikel "311", artikel "312"]
structure Diefstalomstandigheden where
  /-- Art. 311 lid 1 onder 1°. -/
  veeUitDeWeide : Bool := false
  /-- 2°: bij brand, ontploffing, watersnood, schipbreuk, stranding, spoorwegongeval, oproer, muiterij of oorlogsnood. -/
  bijRamp : Bool := false
  /-- 3°: in een woning of op een besloten erf met woning, buiten weten of tegen de wil van de rechthebbende. -/
  inWoningOngewenst : Bool := false
  personen : Nat := 1
  /-- Braak, inklimming, valse sleutels of een valse order (art. 311 lid 1 onder 5° en 312 lid 2 onder 3°). -/
  braakOfValseSleutel : Bool := false
  /-- Verbreking, een valse naam of hoedanigheid, listige kunstgrepen of een samenweefsel van verdichtsels: alleen art. 311. -/
  list : Bool := false
  /-- Een vals kostuum: alleen art. 312. -/
  valsKostuum : Bool := false
  oogmerkTerroristischVoorbereiden : Bool := false
  /-- Art. 312 lid 2 onder 1°: 's nachts in een woning of op een besloten erf, op de openbare weg, of in een rijdende
  trein. -/
  nachtelijkeWoningWegOfTrein : Bool := false
  gevolg : Letselgevolg := .geen
  deriving DecidableEq, Repr

/-- Een diefstal. -/
@[artikel "310"]
structure Diefstal where
  weggenomen : Bool := true
  vanEenAnder : Bool := true
  oogmerkWederrechtelijkeToeeigening : Bool := true
  /-- Art. 312 lid 1: geweld of bedreiging tegen personen, om de diefstal voor te bereiden, gemakkelijk te maken, te vluchten
  of de buit te houden. -/
  geweldTegenPersonen : Bool := false
  omstandigheden : Diefstalomstandigheden := {}
  deriving DecidableEq, Repr

/-- Art. 312 lid 2 en 3, ook van toepassing op afpersing (art. 317 lid 3): het onderdeel dat de straf bepaalt. -/
@[artikel "312" 2, artikel "312" 3]
def Diefstalomstandigheden.bijGeweld (o : Diefstalomstandigheden) : Strafbepaling :=
  (hoogsteTrede
    [(o.gevolg == .dood, art312_lid3), (o.oogmerkTerroristischVoorbereiden, art312_lid2 5),
     (o.gevolg == .zwaarLetsel, art312_lid2 4), (o.braakOfValseSleutel || o.valsKostuum, art312_lid2 3),
     (decide (2 ≤ o.personen), art312_lid2 2), (o.nachtelijkeWoningWegOfTrein, art312_lid2 1)]).getD art312_lid1

/-- Art. 311: het onderdeel dat de straf op diefstal zonder geweld bepaalt; anders art. 310. -/
@[artikel "311" 1, artikel "311" 2]
def Diefstalomstandigheden.zonderGeweld (o : Diefstalomstandigheden) : Strafbepaling :=
  let braak := o.braakOfValseSleutel || o.list
  (hoogsteTrede
    [(o.inWoningOngewenst && (decide (2 ≤ o.personen) || braak), art311_lid2),
     (o.oogmerkTerroristischVoorbereiden, art311_lid1 6), (braak, art311_lid1 5), (decide (2 ≤ o.personen), art311_lid1 4),
     (o.inWoningOngewenst, art311_lid1 3), (o.bijRamp, art311_lid1 2), (o.veeUitDeWeide, art311_lid1 1)]).getD art310

/-- Art. 310–312: welke bepaling geldt? -/
@[artikel "310", artikel "311" 1, artikel "311" 2, artikel "312" 1, artikel "312" 2, artikel "312" 3]
def Diefstal.toepasselijk (d : Diefstal) : Option Strafbepaling :=
  (if d.geweldTegenPersonen then d.omstandigheden.bijGeweld else d.omstandigheden.zonderGeweld).als
    (d.weggenomen && d.vanEenAnder && d.oogmerkWederrechtelijkeToeeigening)

/-- **Voor een woninginbraak maakt een terroristisch doel niets uit.** Het oogmerk een aanslag voor te bereiden brengt een gewone
diefstal van vier op zes jaar, maar bij inbraak in een woning blijft het negen. Waar andere artikelen een derde toevoegen
(art. 225 lid 3, 322a, 326 lid 2), geeft art. 311 een vast maximum. -/
theorem diefstal_terrorisme :
    let i : Diefstalomstandigheden := { inWoningOngewenst := true, braakOfValseSleutel := true }
    ({ i with oogmerkTerroristischVoorbereiden := true } : Diefstalomstandigheden).zonderGeweld = i.zonderGeweld ∧
    ({ oogmerkTerroristischVoorbereiden := true } : Diefstalomstandigheden).zonderGeweld.gevangenis = jaar 6 := by decide

/-- **Bij een inbreker kan de staat nu ook onverklaard bezit van de laatste zes jaar afpakken, bij een gewone dief niet.** De ruime ontneming van
art. 36e lid 3 vraagt een misdrijf met een boete van de vijfde categorie; art. 311 lid 1 heeft die sinds 1 januari 2026. -/
theorem diefstal_ontneming (n : Nat) : art36e_mogelijk true true .misdrijf (art311_lid1 n).straf (.aannemelijk true) = true ∧
    art36e_mogelijk true true .misdrijf art310.straf (.aannemelijk true) = false := ⟨rfl, by decide⟩

/-- Art. 313: ontzetting bij diefstal. -/
@[artikel "313"]
def art313_bijkomend (diefstal : Bool) : Bijkomend := if diefstal then { rechten := rechten1_2_4 } else {}

/-- Art. 314 lid 1: stroperij. -/
@[artikel "314" 1]
def art314_lid1 : Strafbepaling := strafbaar sr!"314" 1 (gevangenisOfBoete (maand 1) .tweede)
/-- Art. 314 lid 2: herhaling binnen twee jaar. -/
@[artikel "314" 2]
def art314_lid2 : Strafbepaling := strafbaar sr!"314" 2 (gevangenisOfBoete (maand 2) .tweede)
/-- Art. 315 lid 1 onder 1°: stroperij met vaartuigen, wagens of dieren. -/
@[artikel "315" 1]
def art315_onder1 : Strafbepaling := strafbaar sr!"315" 1 (gevangenisOfBoete (jaar 3) .vierde) 1
/-- Art. 315 lid 1 onder 2°: stroperij onder een omstandigheid van art. 311 lid 1 onder 2° tot en met 5°. -/
@[artikel "315" 1]
def art315_onder2 : Strafbepaling := strafbaar sr!"315" 1 (gevangenisOfBoete (jaar 3) .vierde) 2

/-- Art. 314 en 315: stroperij: zonder geweld zand, aarde, veen, riet, hout, vruchten, gras of andere genoemde veldopbrengst van
een ander wegnemen om zich die wederrechtelijk toe te eigenen. -/
@[artikel "314" 1, artikel "314" 2, artikel "315" 1]
def stroperij_toepasselijk (genoemdeVeldopbrengst metVervoermiddel : Bool) (d : Diefstal) (dagenSindsVeroordeling : Option Nat) :
    Option Strafbepaling :=
  let o := d.omstandigheden
  (if metVervoermiddel then art315_onder1
    else if o.bijRamp || o.inWoningOngewenst || 2 ≤ o.personen || o.braakOfValseSleutel || o.list then art315_onder2
    else if dagenSindsVeroordeling.any (decide <| · < jaar 2) then art314_lid2 else art314_lid1).als
    (genoemdeVeldopbrengst && !d.geweldTegenPersonen && d.weggenomen && d.vanEenAnder && d.oogmerkWederrechtelijkeToeeigening)

/-- **Een kar maakt van een maand drie jaar.** Appels rapen in een boomgaard levert een maand op, dezelfde appels met een
kruiwagen of met zijn tweeën drie jaar: een sprong die in de titel nergens anders voorkomt. -/
theorem stroperij_sprong : art315_onder1.gevangenis = 36 * art314_lid1.gevangenis ∧
    3 * art310.gevangenis = 2 * (art311_lid1 4).gevangenis := by decide

/-- Art. 315 lid 2: ontzetting bij gekwalificeerde stroperij. -/
@[artikel "315" 2]
def art315_bijkomend : Bijkomend := { rechten := rechten1_2_4 }

/-- De band tussen dader en slachtoffer (art. 316). -/
@[artikel "316" 1, artikel "316" 2]
inductive Vermogensband where
  /-- Echtgenoot; gescheiden van tafel en bed of van goederen, of niet. -/
  | echtgenoot (gescheidenVanTafelEnBedOfGoederen : Bool)
  /-- Bloed- of aanverwant in de rechte lijn. -/
  | rechteLijn
  /-- Bloed- of aanverwant in de zijlijn, met de graad. -/
  | zijlijn (graad : Nat)
  | geen
  deriving DecidableEq, Repr

/-- Hoe de vervolging kan plaatsvinden. -/
@[artikel "316" 1, artikel "316" 2]
inductive Vervolging where
  | uitgesloten | opKlacht | vrij
  deriving DecidableEq, Repr

/-- Art. 316: de vervolging van de echtgenoot is uitgesloten; van de gescheiden echtgenoot en naaste familie vergt zij een
klacht. De klachttermijn begint pas als de klager weet wie de verdachte is (lid 3, zie `art316_lid3_begin`). -/
@[artikel "316" 1, artikel "316" 2]
def Vermogensband.vervolging : Vermogensband → Vervolging
  | .echtgenoot false => .uitgesloten
  | .echtgenoot true | .rechteLijn => .opKlacht
  | .zijlijn g => if g = 2 then .opKlacht else .vrij
  | .geen => .vrij

/-- Art. 316 lid 3: de termijn van art. 66 loopt vanaf de dag nadat de identiteit van de verdachte bekend werd. -/
@[artikel "316" 3]
def art316_lid3_begin (kennisFeit kennisIdentiteit : Nat) (onderLid2 : Bool) : Nat :=
  if onderLid2 then kennisIdentiteit + 1 else kennisFeit + 1

/-- Art. 319, 324, 338, 348 lid 3 en 353 verklaren art. 316 van toepassing op afpersing, verduistering, bedrog, het onttrekken
aan pandrecht en vernieling. -/
@[artikel "316", artikel "319", artikel "324", artikel "338", artikel "348" 3, artikel "353"]
def art316_geldtVoor (a : Artikelnr) : Bool := srs!"310 t/m 339, 348, 350 t/m 354b".bevat a

/-- **Wie zijn echtgenoot met geweld berooft of afperst, wordt daarvoor niet vervolgd.** Art. 316 geldt voor alle misdrijven van
titel XXII en via art. 319 voor afpersing, zonder uitzondering voor geweld of dodelijke afloop. Over blijft de vervolging
wegens het geweld zelf, zoals mishandeling. -/
theorem echtgenoot_beroving : [art312_lid1, art312_lid2 4, art312_lid3].all (art316_geldtVoor ·.plaats.artikel) = true ∧
    art316_geldtVoor sr!"317" = true ∧ (Vermogensband.echtgenoot false).vervolging = .uitgesloten := by decide

/-- De strafbepalingen van titel XXII. -/
def titelXXII : List Strafbepaling :=
  [art310] ++ [1, 2, 3, 4, 5, 6].map art311_lid1 ++ [art311_lid2, art312_lid1] ++ [1, 2, 3, 4, 5].map art312_lid2 ++
    [art312_lid3, art314_lid1, art314_lid2, art315_onder1, art315_onder2]

/-! ## Titel XXIII: afpersing en afdreiging -/

/-- Art. 317 lid 1: afpersing door geweld of bedreiging met geweld. -/
@[artikel "317" 1]
def art317_lid1 : Strafbepaling := strafbaar sr!"317" 1 (gevangenisOfBoete (jaar 9) .vijfde)
/-- Art. 317 lid 2: door de bedreiging opgeslagen gegevens te wissen of ontoegankelijk te maken. -/
@[artikel "317" 2]
def art317_lid2 : Strafbepaling := strafbaar sr!"317" 2 art317_lid1.straf
/-- Art. 317 lid 3: de straffen van art. 312 lid 2 en 3. -/
@[artikel "317" 3]
def art317_lid3 (dood : Bool) : Strafbepaling :=
  strafbaar sr!"317" 3 (if dood then art312_lid3.straf else (art312_lid2 1).straf)
/-- Art. 318 lid 1: afdreiging. -/
@[artikel "318" 1]
def art318_lid1 : Strafbepaling := strafbaar sr!"318" 1 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 318 lid 2: om een terroristisch misdrijf voor te bereiden: een derde hoger. -/
@[artikel "318" 2]
def art318_lid2 : Strafbepaling := strafbaar sr!"318" 2 art318_lid1.straf.terroristischVoorbereidend

/-- Waarmee iemand wordt gedwongen (art. 317 en 318). -/
@[artikel "317" 1, artikel "317" 2, artikel "318" 1]
inductive Afpersingsmiddel where
  | geweldOfBedreiging
  | bedreigingGegevensWissen
  /-- Bedreiging met smaad, smaadschrift of het openbaren van een geheim. -/
  | bedreigingMetOnthulling
  deriving DecidableEq, Repr

/-- Art. 317 en 318: iemand dwingen tot afgifte van een goed, het aangaan of tenietdoen van een schuld, of het geven van
gegevens. -/
@[artikel "317" 1, artikel "317" 2, artikel "317" 3, artikel "318" 1, artikel "318" 2]
def afpersing_toepasselijk (m : Afpersingsmiddel) (oogmerkBevoordeling gedwongenTotPrestatie : Bool)
    (o : Diefstalomstandigheden := {}) : Option Strafbepaling :=
  (match m with
    | .bedreigingMetOnthulling => if o.oogmerkTerroristischVoorbereiden then art318_lid2 else art318_lid1
    | _ => if o.bijGeweld == art312_lid1 then (if m == Afpersingsmiddel.geweldOfBedreiging then art317_lid1 else art317_lid2)
        else art317_lid3 (o.bijGeweld == art312_lid3)).als (oogmerkBevoordeling && gedwongenTotPrestatie)

/-- Art. 318 lid 3: afdreiging wordt alleen op klacht vervolgd, afpersing ambtshalve (behoudens art. 319). -/
@[artikel "318" 3]
def Afpersingsmiddel.klachtNodig (m : Afpersingsmiddel) : Bool := m == .bedreigingMetOnthulling

/-- **Dreigen bestanden te wissen weegt even zwaar als dreigen met geweld.** Dreigen met een onthulling, ook van gestolen
bestanden, is geen afpersing maar afdreiging: vier jaar in plaats van negen, en alleen op klacht. -/
theorem gijzelsoftware : (afpersing_toepasselijk .bedreigingGegevensWissen true true).map (·.gevangenis) = some (jaar 9) ∧
    (afpersing_toepasselijk .bedreigingMetOnthulling true true).map (·.gevangenis) = some (jaar 4) ∧
    Afpersingsmiddel.klachtNodig .bedreigingMetOnthulling = true := by decide

/-- Art. 320: ontzetting bij titel XXIII. -/
@[artikel "320"]
def art320_bijkomend : Bijkomend := { rechten := rechten1_2_4 }

/-- De strafbepalingen van titel XXIII. -/
def titelXXIII : List Strafbepaling :=
  [art317_lid1, art317_lid2, art317_lid3 false, art317_lid3 true, art318_lid1, art318_lid2]

/-! ## Titel XXIV: verduistering -/

/-- Art. 321: verduistering. -/
@[artikel "321"]
def art321 : Strafbepaling := strafbaar sr!"321" 0 (gevangenisOfBoete (jaar 3) .vijfde)
/-- Art. 322: verduistering in dienstbetrekking, in beroep of tegen vergoeding. -/
@[artikel "322"]
def art322 : Strafbepaling := strafbaar sr!"322" 0 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 323: verduistering door bewaarnemers uit noodzaak, voogden, curators, bewindvoerders, executeurs, vereffenaars en
beheerders. -/
@[artikel "323"]
def art323 : Strafbepaling := strafbaar sr!"323" 0 (gevangenisOfBoete (jaar 5) .vijfde)
/-- Art. 323a: subsidie of ander doelgeld voor iets anders gebruiken. -/
@[artikel "323a"]
def art323a : Strafbepaling := strafbaar sr!"323a" 0 (gevangenisOfBoete (jaar 4) .vijfde)

/-- Waarom de dader het goed onder zich heeft. -/
@[artikel "321", artikel "322", artikel "323"]
inductive Houderschap where
  /-- Art. 321: anders dan door misdrijf. -/ | gewoon
  /-- Art. 322: persoonlijke dienstbetrekking, beroep of geldelijke vergoeding. -/ | dienstBeroepOfVergoeding
  /-- Art. 323. -/ | bijzonderVertrouwen
  /-- Door misdrijf verkregen: geen verduistering. -/ | doorMisdrijf
  deriving DecidableEq, Repr

/-- Art. 322a: met het oogmerk een terroristisch misdrijf voor te bereiden: een derde hoger, voor art. 321 en 322. -/
@[artikel "322a"]
def art322a (b : Strafbepaling) : Strafbepaling :=
  if srs!"321, 322".bevat b.plaats.artikel then strafbaar sr!"322a" 0 b.straf.terroristischVoorbereidend else b

/-- Art. 321–323: welke bepaling geldt voor opzettelijke, wederrechtelijke toe-eigening van andermans goed? -/
@[artikel "321", artikel "322", artikel "322a", artikel "323"]
def verduistering_toepasselijk (h : Houderschap) (opzettelijkeWederrechtelijkeToeeigening vanEenAnder : Bool)
    (oogmerkTerroristischVoorbereiden : Bool := false) : Option Strafbepaling :=
  let basis := match h with
    | .gewoon => some art321 | .dienstBeroepOfVergoeding => some art322 | .bijzonderVertrouwen => some art323 | .doorMisdrijf => none
  if opzettelijkeWederrechtelijkeToeeigening && vanEenAnder then
    basis.map fun b => if oogmerkTerroristischVoorbereiden then art322a b else b
  else none

/-- Art. 323a: middelen die de overheid of een volkenrechtelijke organisatie voor een bepaald doel gaf. -/
@[artikel "323a"]
def art323a_vervuld (opzettelijkEnWederrechtelijk middelenMetDoel voorAnderDoel : Bool) : Bool :=
  opzettelijkEnWederrechtelijk && middelenMetDoel && voorAnderDoel

/-- **De curator die voor een aanslag verduistert, is goedkoper uit dan de kassier.** Art. 322a noemt art. 323 en 323a niet:
vijf jaar tegen vijf jaar en vier maanden, terwijl art. 323 anders de zwaarste is. -/
theorem art322a_zonder323 :
    (verduistering_toepasselijk .bijzonderVertrouwen true true true).map (·.gevangenis) = some (jaar 5) ∧
    (verduistering_toepasselijk .dienstBeroepOfVergoeding true true true).map (·.gevangenis) = some (jaar 5 + maand 4) := by
  decide

/-- Art. 325: de bijkomende straffen van titel XXIV. -/
@[artikel "325" 1, artikel "325" 2]
def art325_bijkomend (inBeroepBegaan : Bool) : Bijkomend :=
  { rechten := rechten1_2_4, beroep := inBeroepBegaan, openbaarmaking := true }

/-- De strafbepalingen van titel XXIV. -/
def titelXXIV : List Strafbepaling := [art321, art322, art322a art321, art322a art322, art323, art323a]

/-! ## Titel XXV: bedrog -/

/-- Art. 326 lid 1: oplichting. -/
@[artikel "326" 1]
def art326_lid1 : Strafbepaling := strafbaar sr!"326" 1 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 326 lid 2: om een terroristisch misdrijf voor te bereiden: een derde hoger. -/
@[artikel "326" 2]
def art326_lid2 : Strafbepaling := strafbaar sr!"326" 2 art326_lid1.straf.terroristischVoorbereidend

/-- Art. 326: welk lid geldt? De middelen zijn een valse naam of hoedanigheid, listige kunstgrepen of een samenweefsel van
verdichtsels; de prestatie is afgifte van een goed, een dienst, gegevens, of het aangaan of tenietdoen van een schuld. -/
@[artikel "326" 1, artikel "326" 2]
def art326_toepasselijk (oogmerkBevoordeling oplichtingsmiddel bewogenTotPrestatie oogmerkTerroristischVoorbereiden : Bool) :
    Option Strafbepaling :=
  (if oogmerkTerroristischVoorbereiden then art326_lid2 else art326_lid1).als
    (oogmerkBevoordeling && oplichtingsmiddel && bewogenTotPrestatie)

/-- Art. 326a: beroepsmatig of uit gewoonte kopen zonder te betalen. -/
@[artikel "326a"]
def art326a : Strafbepaling := strafbaar sr!"326a" 0 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 326e: beroepsmatig of uit gewoonte online verkopen zonder te leveren. -/
@[artikel "326e"]
def art326e : Strafbepaling := strafbaar sr!"326e" 0 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 326a en 326e: het oogmerk moet al bij de koop of verkoop bestaan. Eén keer is niet genoeg. -/
@[artikel "326a", artikel "326e"]
def wanprestatie_toepasselijk (beroepOfGewoonte alsKoper viaGeautomatiseerdWerk oogmerkNietBetalenOfLeveren : Bool) :
    Option Strafbepaling :=
  if alsKoper then art326a.als (beroepOfGewoonte && oogmerkNietBetalenOfLeveren)
  else art326e.als (beroepOfGewoonte && viaGeautomatiseerdWerk && oogmerkNietBetalenOfLeveren)

/-- **Niet leveren is alleen online strafbaar.** Een verkoper die op de markt telkens geld aanneemt en niets levert, valt buiten
art. 326e, tenzij hij de middelen van oplichting gebruikt. Bij kopen maakt het kanaal niet uit. -/
theorem art326e_alleenOnline : wanprestatie_toepasselijk true false false true = none ∧
    wanprestatie_toepasselijk true true false true = some art326a := by decide

/-- Art. 326b: een vals kunstwerk maken of verhandelen. -/
@[artikel "326b"]
def art326b : Strafbepaling := strafbaar sr!"326b" 0 (gevangenisOfBoete (jaar 2) .vijfde)
/-- Art. 326b: 1° een naam of teken vals plaatsen of vervalsen om een werk aan die persoon toe te schrijven; 2° zo'n werk
opzettelijk verkopen, aanbieden, afleveren, in voorraad hebben of invoeren als echt. -/
@[artikel "326b"]
def art326b_vervuld (valseNaamOfTeken oogmerkToeschrijving opzettelijkVerhandeldAlsEcht : Bool) : Bool :=
  valseNaamOfTeken && (oogmerkToeschrijving || opzettelijkVerhandeldAlsEcht)

/-- Art. 326c lid 1: een telecommunicatiedienst gebruiken zonder volledig te betalen. -/
@[artikel "326c" 1]
def art326c_lid1 : Strafbepaling := strafbaar sr!"326c" 1 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 326c lid 2: middelen daarvoor aanbieden, voorhanden hebben of maken. -/
@[artikel "326c" 2]
def art326c_lid2 : Strafbepaling := strafbaar sr!"326c" 2 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 326c lid 3: van lid 2 een beroep of bedrijf maken. -/
@[artikel "326c" 3]
def art326c_lid3 : Strafbepaling := strafbaar sr!"326c" 3 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 326c: welk lid geldt? -/
@[artikel "326c" 1, artikel "326c" 2, artikel "326c" 3]
def art326c_toepasselijk (oogmerkNietVolledigBetalen technischeIngreepOfValseSignalen middelAangebodenVoorhandenOfGemaakt
    opzet beroepOfBedrijf : Bool) : Option Strafbepaling :=
  art326c_lid1.als (oogmerkNietVolledigBetalen && technischeIngreepOfValseSignalen) <|>
    (if beroepOfBedrijf then art326c_lid3 else art326c_lid2).als (opzet && middelAangebodenVoorhandenOfGemaakt)

/-- Art. 326d: een bedrijf of organisatie misleiden om een betaling te krijgen. -/
@[artikel "326d"]
def art326d : Strafbepaling := strafbaar sr!"326d" 0 (gevangenisOfBoete (jaar 2) .vijfde)
/-- Art. 326d: de betaling hoeft niet te volgen; een bedrieglijke handeling met dat doel is genoeg. -/
@[artikel "326d"]
def art326d_vervuld (oogmerkBevoordeling bedrieglijkeHandeling doelBetalingDoorBedrijf : Bool) : Bool :=
  oogmerkBevoordeling && bedrieglijkeHandeling && doelBetalingDoorBedrijf

/-- Art. 327: een verzekeraar misleiden bij het sluiten van de verzekering. -/
@[artikel "327"]
def art327 : Strafbepaling := strafbaar sr!"327" 0 (gevangenisOfBoete (jaar 1) .vijfde)
/-- Art. 327: zonder de listige kunstgrepen was de overeenkomst niet, of anders, gesloten. -/
@[artikel "327"]
def art327_vervuld (listigeKunstgrepen verzekeraarDwaalt overeenkomstAndersGesloten : Bool) : Bool :=
  listigeKunstgrepen && verzekeraarDwaalt && overeenkomstAndersGesloten

/-- Art. 328: verzekerd goed in brand steken of een verzekerd vaartuig laten verongelukken. -/
@[artikel "328"]
def art328 : Strafbepaling := strafbaar sr!"328" 0 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 328: met het oogmerk van bevoordeling ten nadele van de verzekeraar. -/
@[artikel "328"]
def art328_vervuld (oogmerkTenNadeleVerzekeraar brandOfOntploffingInVerzekerdGoed verzekerdVaartuigVernield : Bool) : Bool :=
  oogmerkTenNadeleVerzekeraar && (brandOfOntploffingInVerzekerdGoed || verzekerdVaartuigVernield)

/-- **Een verzekeraar oplichten bij het sluiten is het lichtste bedrog.** Art. 327 stelt een jaar, een kwart van gewone
oplichting, hoewel een verzekeringsdekking ook een schuld is die iemand door listige kunstgrepen aangaat. Als bijzondere
bepaling gaat art. 327 voor (art. 55 lid 2). -/
theorem art327_licht : art326_lid1.gevangenis = 4 * art327.gevangenis ∧ art328.straf = art326_lid1.straf := by decide

/-- Art. 328bis: oneerlijke mededinging. -/
@[artikel "328bis"]
def art328bis : Strafbepaling := strafbaar sr!"328bis" 0 (gevangenisOfBoete (jaar 1) .vijfde)
/-- Art. 328bis: de bestanddelen. -/
@[artikel "328bis"]
def art328bis_vervuld (oogmerkHandelsdebiet misleidendeHandeling nadeelConcurrentenMogelijk : Bool) : Bool :=
  oogmerkHandelsdebiet && misleidendeHandeling && nadeelConcurrentenMogelijk

/-- Art. 328ter lid 1: niet-ambtelijke omkoping, wie aanneemt of vraagt. -/
@[artikel "328ter" 1]
def art328ter_lid1 : Strafbepaling := strafbaar sr!"328ter" 1 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 328ter lid 2: wie geeft of aanbiedt. -/
@[artikel "328ter" 2]
def art328ter_lid2 : Strafbepaling := strafbaar sr!"328ter" 2 art328ter_lid1.straf
/-- Art. 328ter lid 4: aannemen vóór of na het dienstverband. -/
@[artikel "328ter" 4]
def art328ter_lid4 : Strafbepaling := strafbaar sr!"328ter" 4 art328ter_lid1.straf
/-- Art. 328ter lid 5: geven vóór of na het dienstverband. -/
@[artikel "328ter" 5]
def art328ter_lid5 : Strafbepaling := strafbaar sr!"328ter" 5 art328ter_lid1.straf

/-- Het moment ten opzichte van de dienstbetrekking of last. -/
@[artikel "328ter" 4, artikel "328ter" 5]
inductive Diensttijd where
  | tijdens
  /-- In het vooruitzicht; de betrekking moet dan gevolgd zijn. -/
  | vooraf (gevolgd : Bool)
  | erna
  deriving DecidableEq, Repr

/-- Art. 328ter: welk lid geldt? De werknemer moet in strijd met zijn plicht handelen, waaronder het verzwijgen van de gift
tegenover zijn werkgever (lid 3); de gever moet dat redelijkerwijs aannemen. Ambtenaren vallen onder art. 177 en 363. Lid 6 (ten behoeve
van een buitenlandse mogendheid) staat in `Strafbepaling.voorMogendheid`. -/
@[artikel "328ter" 1, artikel "328ter" 2, artikel "328ter" 3, artikel "328ter" 4, artikel "328ter" 5]
def art328ter_toepasselijk (ambtenaar dienstbetrekkingOfLast giftBelofteOfDienst neemtAanOfVraagt strijdMetPlicht
    verzwijgtTegenoverWerkgever : Bool) (t : Diensttijd) : Option Strafbepaling :=
  (match t, neemtAanOfVraagt with
    | .tijdens, true => art328ter_lid1
    | .tijdens, false => art328ter_lid2
    | _, true => art328ter_lid4
    | _, false => art328ter_lid5).als
    (!ambtenaar && dienstbetrekkingOfLast && giftBelofteOfDienst && (strijdMetPlicht || verzwijgtTegenoverWerkgever) &&
      t != Diensttijd.vooraf false)

/-- Art. 328quater lid 1: een gift aannemen in verband met een wettelijke tap- of inlichtingenplicht. -/
@[artikel "328quater" 1]
def art328quater_lid1 : Strafbepaling := strafbaar sr!"328quater" 1 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 328quater lid 2: zo'n gift doen. -/
@[artikel "328quater" 2]
def art328quater_lid2 : Strafbepaling := strafbaar sr!"328quater" 2 art328quater_lid1.straf
/-- Art. 328quater: welk lid geldt? Anders dan bij art. 328ter hoeft er geen plicht te zijn geschonden. -/
@[artikel "328quater" 1, artikel "328quater" 2]
def art328quater_toepasselijk (giftOfBelofte neemtAan verbandMetTelecomplicht : Bool) : Option Strafbepaling :=
  (if neemtAan then art328quater_lid1 else art328quater_lid2).als (giftOfBelofte && verbandMetTelecomplicht)

/-- Art. 329: bedrog door de verkoper. -/
@[artikel "329"]
def art329 : Strafbepaling := strafbaar sr!"329" 0 (gevangenisOfBoete (jaar 1) .vijfde)
/-- Art. 329: 1° opzettelijk iets anders leveren dan het aangewezen voorwerp; 2° met listige kunstgrepen bedriegen over aard,
hoedanigheid of hoeveelheid. -/
@[artikel "329"]
def art329_vervuld (opzettelijkAnderVoorwerpGeleverd listigOverAardOfHoeveelheid : Bool) : Bool :=
  opzettelijkAnderVoorwerpGeleverd || listigOverAardOfHoeveelheid

/-- Art. 329bis: hetzelfde cognossement aan verschillende verkrijgers verkopen. -/
@[artikel "329bis"]
def art329bis : Strafbepaling := strafbaar sr!"329bis" 0 (gevangenisOfBoete (jaar 2) .vijfde)
/-- Art. 329bis: de bestanddelen. -/
@[artikel "329bis"]
def art329bis_vervuld (houderCognossement opzettelijkMeerdereExemplarenBezwarend verschillendeVerkrijgers : Bool) : Bool :=
  houderCognossement && opzettelijkMeerdereExemplarenBezwarend && verschillendeVerkrijgers

/-- Art. 330: vervalste etenswaren, dranken of geneesmiddelen verkopen. -/
@[artikel "330" 1]
def art330 : Strafbepaling := strafbaar sr!"330" 1 (gevangenisOfBoete (jaar 3) .vijfde)
/-- Art. 330: vervalst is een waar als bijmenging van vreemde bestanddelen de waarde of bruikbaarheid vermindert (lid 2). -/
@[artikel "330" 1, artikel "330" 2]
def art330_vervuld (verkochtAangebodenOfGeleverd weetVervalst verzwegen bijgemengd waardeOfBruikbaarheidMinder : Bool) : Bool :=
  verkochtAangebodenOfGeleverd && weetVervalst && verzwegen && bijgemengd && waardeOfBruikbaarheidMinder

/-- Art. 331: gevaarlijk bedrog bij een bouwwerk of bouwmaterialen. -/
@[artikel "331" 1]
def art331_lid1 : Strafbepaling := strafbaar sr!"331" 1 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 331 lid 2: de toezichthouder die het toelaat. -/
@[artikel "331" 2]
def art331_lid2 : Strafbepaling := strafbaar sr!"331" 2 art331_lid1.straf
/-- Art. 332: gevaarlijk bedrog bij levering aan vloot of leger. -/
@[artikel "332" 1]
def art332_lid1 : Strafbepaling := strafbaar sr!"332" 1 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 332 lid 2: de toezichthouder die het toelaat. -/
@[artikel "332" 2]
def art332_lid2 : Strafbepaling := strafbaar sr!"332" 2 art332_lid1.straf

/-- Art. 331 en 332: welk lid geldt? Bij bouw telt gevaar voor personen, goederen of de staat in oorlogstijd; bij levering aan
de krijgsmacht alleen het laatste. -/
@[artikel "331" 1, artikel "331" 2, artikel "332" 1, artikel "332" 2]
def leveringsbedrog_toepasselijk (krijgsmacht bedrieglijkeHandeling gevaarPersonenOfGoederen gevaarStaatInOorlog
    toezichthouder opzettelijkToegelaten : Bool) : Option Strafbepaling :=
  let gevaar := gevaarStaatInOorlog || (!krijgsmacht && gevaarPersonenOfGoederen)
  (match krijgsmacht, toezichthouder with
    | true, false => art332_lid1 | true, true => art332_lid2 | false, false => art331_lid1 | false, true => art331_lid2).als
    (gevaar && bedrieglijkeHandeling && (!toezichthouder || opzettelijkToegelaten))

/-- **Ondeugdelijke munitie die alleen soldaten in gevaar brengt, valt buiten art. 332.** Het gevaar moet de veiligheid van de
staat in oorlogstijd raken. Voor een brug zou gevaar voor personen genoeg zijn. -/
theorem art332_gevaarPersonen : leveringsbedrog_toepasselijk true true true false false false = none ∧
    leveringsbedrog_toepasselijk false true true false false false = some art331_lid1 := by decide

/-- Art. 333: grensafbakening van erven wijzigen. -/
@[artikel "333"]
def art333 : Strafbepaling := strafbaar sr!"333" 0 (gevangenisOfBoete (jaar 2) .vijfde)
/-- Art. 333: vernielen, verplaatsen, verwijderen of onbruikbaar maken, om zich of een ander te bevoordelen. -/
@[artikel "333"]
def art333_vervuld (oogmerkBevoordeling erfafscheidingAangetast : Bool) : Bool := oogmerkBevoordeling && erfafscheidingAangetast

/-- Art. 334: prijzen beïnvloeden met een leugenachtig bericht. -/
@[artikel "334"]
def art334 : Strafbepaling := strafbaar sr!"334" 0 (gevangenisOfBoete (jaar 2) .vijfde)
/-- Art. 334: de prijs van koopwaar, fondsen of geldswaardig papier moet werkelijk stijgen of dalen. -/
@[artikel "334"]
def art334_vervuld (oogmerkBevoordeling leugenachtigBerichtVerspreid prijsVeranderd : Bool) : Bool :=
  oogmerkBevoordeling && leugenachtigBerichtVerspreid && prijsVeranderd

/-- Art. 336: opzettelijk een onware balans, staat of toelichting openbaar maken. -/
@[artikel "336"]
def art336 : Strafbepaling := strafbaar sr!"336" 0 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 336: de koopman (art. 84bis), bestuurder, beherende vennoot of commissaris; ook opzettelijk toelaten telt. -/
@[artikel "336"]
def art336_vervuld (koopmanBestuurderVennootOfCommissaris onwaarStuk opzettelijkOpenbaarGemaaktOfToegelaten : Bool) : Bool :=
  koopmanBestuurderVennootOfCommissaris && onwaarStuk && opzettelijkOpenbaarGemaaktOfToegelaten

/-- Art. 337 lid 1: handel in valse merken en nagemaakte waren. -/
@[artikel "337" 1]
def art337_lid1 : Strafbepaling := strafbaar sr!"337" 1 (gevangenisOfBoete (jaar 1) .vijfde)
/-- Art. 337 lid 3: als beroep of bedrijf. -/
@[artikel "337" 3]
def art337_lid3 : Strafbepaling := strafbaar sr!"337" 3 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 337 lid 4: met te duchten gemeen gevaar voor personen of goederen. -/
@[artikel "337" 4]
def art337_lid4 : Strafbepaling := strafbaar sr!"337" 4 (gevangenisOfBoete (jaar 4) .vijfde)

/-- Art. 337 lid 1: wat er vals is. -/
@[artikel "337" 1]
inductive Namaak where
  /-- a: valse, vervalste of wederrechtelijk vervaardigde merken. -/ | merk
  /-- b: waren met andermans handelsnaam of merk. -/ | andermansNaamOfMerk
  /-- c: waren met een valse plaatsnaam en een verdichte handelsnaam. -/ | valseHerkomst
  /-- d: waren met een, ook licht afwijkend, nagebootste handelsnaam of merk. -/ | nagebootst
  /-- e: waren met het uiterlijk van andermans tekening of model. -/ | model
  deriving DecidableEq, Repr

/-- Art. 337: welk lid geldt? Lid 2: enkele stuks in voorraad, uitsluitend voor eigen gebruik, is niet strafbaar. -/
@[artikel "337" 1, artikel "337" 2, artikel "337" 3, artikel "337" 4]
def art337_toepasselijk (_n : Namaak) (opzet verhandeldOfInvoer inVoorraad enkeleVoorEigenGebruik beroepOfBedrijf gemeenGevaar :
    Bool) : Option Strafbepaling :=
  (if gemeenGevaar then art337_lid4 else if beroepOfBedrijf then art337_lid3 else art337_lid1).als
    (opzet && (verhandeldOfInvoer || (inVoorraad && !enkeleVoorEigenGebruik)))

/-- **De vakantieganger met één nepshirt is bij de grens strafbaar, thuis niet.** De uitzondering van lid 2 geldt voor "in
voorraad" hebben, niet voor invoeren. -/
theorem art337_eigenInvoer (n : Namaak) : art337_toepasselijk n true true false true false false = some art337_lid1 ∧
    art337_toepasselijk n true false true true false false = none := by cases n <;> decide

/-- Art. 339: de bijkomende straffen van titel XXV. -/
@[artikel "339" 1, artikel "339" 2]
def art339_bijkomend (a : Artikelnr) (inBeroepBegaan : Bool) : Bijkomend where
  openbaarmaking := TitelBoek2.XXV.artikelen.bevat a
  beroep := inBeroepBegaan && TitelBoek2.XXV.artikelen.bevat a
  rechten := if srs!"326, 328, 331, 332".bevat a then rechten1_2_4 else []

/-- De strafbepalingen van titel XXV. -/
def titelXXV : List Strafbepaling :=
  [art326_lid1, art326_lid2, art326a, art326b, art326c_lid1, art326c_lid2, art326c_lid3, art326d, art326e, art327, art328,
   art328bis, art328ter_lid1, art328ter_lid2, art328ter_lid4, art328ter_lid5, art328quater_lid1, art328quater_lid2, art329,
   art329bis, art330, art331_lid1, art331_lid2, art332_lid1, art332_lid2, art333, art334, art336, art337_lid1, art337_lid3,
   art337_lid4]

/-! ## Titel XXVI: benadeling van schuldeisers -/

/-- Art. 340: buitensporige uitgaven vóór het eigen faillissement. -/
@[artikel "340"]
def art340 : Strafbepaling := strafbaar sr!"340" 0 (gevangenisOfBoete (jaar 2) .vijfde)
/-- Art. 341 lid 1: de failliet die goed onttrekt of een schuldeiser bevoordeelt. -/
@[artikel "341" 1]
def art341_lid1 : Strafbepaling := strafbaar sr!"341" 1 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 341 lid 2: hetzelfde bij de schuldsaneringsregeling. -/
@[artikel "341" 2]
def art341_lid2 : Strafbepaling := strafbaar sr!"341" 2 art341_lid1.straf
/-- Art. 342: de bestuurder die buitensporig uitgeeft. -/
@[artikel "342"]
def art342 : Strafbepaling := strafbaar sr!"342" 0 (gevangenisOfBoete (jaar 2) .vijfde)
/-- Art. 343: de bestuurder die weet dat hij schuldeisers benadeelt. -/
@[artikel "343"]
def art343 : Strafbepaling := strafbaar sr!"343" 0 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 344 lid 1: een buitenstaander bij het faillissement van een ander. -/
@[artikel "344" 1]
def art344_lid1 : Strafbepaling := strafbaar sr!"344" 1 (gevangenisOfBoete (jaar 4 + maand 6) .vijfde)
/-- Art. 344 lid 2: hetzelfde bij de schuldsaneringsregeling. -/
@[artikel "344" 2]
def art344_lid2 : Strafbepaling := strafbaar sr!"344" 2 art344_lid1.straf

/-- Wie bij de insolventie betrokken is. -/
@[artikel "340", artikel "341", artikel "342", artikel "343", artikel "344"]
inductive Insolventierol where
  | failliet
  | schuldsaneriet
  /-- Bestuurder of commissaris van een failliete rechtspersoon. -/
  | bestuurder
  /-- Een ander, bij faillissement of schuldsanering van iemand. -/
  | ander (schuldsanering : Bool)
  deriving DecidableEq, Repr

/-- Art. 348a: wie telt als bestuurder? Ook de feitelijk bestuurder, en die van een vennootschap onder firma of commanditaire
vennootschap. -/
@[artikel "348a" 1, artikel "348a" 2]
def art348a_bestuurder (benoemdBijRechtspersoon feitelijkBestuurder bestuurderVofOfCv : Bool) : Bool :=
  benoemdBijRechtspersoon || feitelijkBestuurder || bestuurderVofOfCv

/-- Een benadeling van schuldeisers. -/
@[artikel "340", artikel "341", artikel "342", artikel "343", artikel "344"]
structure Schuldeisersbenadeling where
  rol : Insolventierol
  /-- Het faillissement of de schuldsanering is er, of is gevolgd. -/
  insolventieGevolgd : Bool := true
  /-- Weet dat schuldeisers in hun verhaal worden benadeeld. -/
  weetVanBenadeling : Bool := false
  goedOnttrokken : Bool := false
  /-- Een schuldeiser wederrechtelijk bevoordeeld; bij een buitenstaander: zichzelf (laten) bevoordelen. -/
  wederrechtelijkBevoordeeld : Bool := false
  /-- Vooraf buitensporig uitgegeven. -/
  buitensporigVooraf : Bool := false
  /-- Een of meer schuldeisers zijn daardoor benadeeld. -/
  schuldeisersBenadeeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 340–344: welke bepaling geldt? -/
@[artikel "340", artikel "341" 1, artikel "341" 2, artikel "342", artikel "343", artikel "344" 1, artikel "344" 2]
def Schuldeisersbenadeling.toepasselijk (s : Schuldeisersbenadeling) : Option Strafbepaling :=
  let bewust := s.weetVanBenadeling && (s.goedOnttrokken || s.wederrechtelijkBevoordeeld)
  let kwistig := s.buitensporigVooraf && s.schuldeisersBenadeeld
  if !s.insolventieGevolgd then none else match s.rol with
  | .failliet => art341_lid1.als bewust <|> art340.als kwistig
  | .schuldsaneriet => art341_lid2.als bewust
  | .bestuurder => art343.als (bewust || (s.weetVanBenadeling && s.buitensporigVooraf)) <|> art342.als kwistig
  | .ander ss => (if ss then art344_lid2 else art344_lid1).als bewust

/-- **Verkwisting vóór de schuldsanering is niet strafbaar.** Art. 340 noemt alleen het faillissement, terwijl de andere artikelen
van deze titel de schuldsaneringsregeling wel gelijkstellen. -/
theorem schuldsanering_verkwisting :
    ({ rol := .schuldsaneriet, buitensporigVooraf := true } : Schuldeisersbenadeling).toepasselijk = none ∧
    ({ rol := .failliet, buitensporigVooraf := true } : Schuldeisersbenadeling).toepasselijk = some art340 := by decide

/-- **Bewust buitensporig uitgeven weegt voor een bestuurder drie keer zo zwaar als voor een failliet mens.** Voor de bestuurder
maakt de wetenschap er zes jaar van (art. 343 onder 2°); bij de failliet blijft het twee, want art. 341 noemt uitgaven
niet. -/
theorem verkwisting_metWetenschap :
    ({ rol := .bestuurder, buitensporigVooraf := true, weetVanBenadeling := true } : Schuldeisersbenadeling).toepasselijk.map
      (·.gevangenis) = some (jaar 6) ∧
    ({ rol := .failliet, buitensporigVooraf := true, weetVanBenadeling := true } : Schuldeisersbenadeling).toepasselijk.map
      (·.gevangenis) = some (jaar 2) := by decide

/-- Art. 344a: opzettelijk geen administratie voeren, bewaren of afgeven; het lid volgt de rol. -/
@[artikel "344a" 1, artikel "344a" 2, artikel "344a" 3]
def art344a (lid : Nat) : Strafbepaling := strafbaar sr!"344a" lid (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 344b: hetzelfde door schuld. -/
@[artikel "344b" 1, artikel "344b" 2, artikel "344b" 3]
def art344b (lid : Nat) : Strafbepaling := strafbaar sr!"344b" lid (gevangenisOfBoete (jaar 1) .vierde)

/-- Het lid van art. 344a en 344b bij de rol. Een buitenstaander heeft geen administratieplicht. -/
@[artikel "344a", artikel "344b"]
def Insolventierol.administratielid : Insolventierol → Option Nat
  | .failliet => some 1 | .bestuurder => some 2 | .schuldsaneriet => some 3 | .ander _ => none

/-- Art. 344a en 344b: welke bepaling geldt? Niet terstond afgeven aan de curator of bewindvoerder is alleen met opzet
strafbaar; gebrekkig voeren of bewaren ook door schuld, maar alleen als het de afhandeling bemoeilijkt. -/
@[artikel "344a" 1, artikel "344a" 2, artikel "344a" 3, artikel "344b" 1, artikel "344b" 2, artikel "344b" 3]
def administratie_toepasselijk (r : Insolventierol) (opzet schuld nietAfgegevenOpVerzoek nietGevoerdOfBewaard
    afhandelingBemoeilijkt : Bool) : Option Strafbepaling :=
  r.administratielid.bind fun l =>
    (art344a l).als (opzet && (nietAfgegevenOpVerzoek || (nietGevoerdOfBewaard && afhandelingBemoeilijkt))) <|>
      (art344b l).als (schuld && nietGevoerdOfBewaard && afhandelingBemoeilijkt)

/-- Art. 345: een geheim voordeel bij een faillissementsakkoord; lid 1 de schuldeiser, lid 2 de schuldenaar of zijn bestuurder. -/
@[artikel "345" 1, artikel "345" 2]
def art345 (lid : Nat) : Strafbepaling := strafbaar sr!"345" lid (gevangenisOfBoete (jaar 1) .vijfde)
/-- Art. 345: alleen als het gerechtelijk akkoord is aangenomen. -/
@[artikel "345" 1, artikel "345" 2]
def art345_toepasselijk (schuldeiser bijzondereVoordelenBedongen akkoordAangenomen : Bool) : Option Strafbepaling :=
  (art345 (if schuldeiser then 1 else 2)).als (bijzondereVoordelenBedongen && akkoordAangenomen)

/-- Art. 347 lid 1: een bestuurder die buiten faillissement de rechtspersoon met buitensporige uitgaven in gevaar brengt. -/
@[artikel "347" 1]
def art347_lid1 : Strafbepaling := strafbaar sr!"347" 1 (gevangenisOfBoete (jaar 2) .vijfde)
/-- Art. 347 lid 2: met het oogmerk zich of een ander te bevoordelen. -/
@[artikel "347" 2]
def art347_lid2 : Strafbepaling := strafbaar sr!"347" 2 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 347: welk lid geldt? -/
@[artikel "347" 1, artikel "347" 2]
def art347_toepasselijk (bestuurderOfCommissaris art342of343 buitensporig ernstigNadeel voortbestaanInGevaar
    oogmerkBevoordeling : Bool) : Option Strafbepaling :=
  (if oogmerkBevoordeling then art347_lid2 else art347_lid1).als
    (bestuurderOfCommissaris && !art342of343 && buitensporig && ernstigNadeel && voortbestaanInGevaar)

/-- Art. 348: goed onttrekken aan een pandrecht, retentierecht of gebruiksrecht (lid 1) of het vernielen (lid 2). De wet noemt
geen geldboete. -/
@[artikel "348" 1, artikel "348" 2]
def art348 (lid : Nat) : Strafbepaling :=
  strafbaar sr!"348" lid { gevangenisstraf := some (.tijdelijk (jaar 1 + maand 6)) }
/-- Art. 348: welk lid geldt? Lid 1 ziet op eigen goed, of op andermans goed ten behoeve van de eigenaar. -/
@[artikel "348" 1, artikel "348" 2]
def art348_toepasselijk (opzet bezwaardGoed eigenOfTenBehoeveVanEigenaar onttrokken vernield : Bool) : Option Strafbepaling :=
  (art348 1).als (opzet && bezwaardGoed && eigenOfTenBehoeveVanEigenaar && onttrokken) <|>
    (art348 2).als (opzet && bezwaardGoed && vernield)

/-- **Art. 348 noemt geen boete, maar die kan er wel komen.** Art. 23 lid 5 stelt dan voor een misdrijf de derde categorie. -/
theorem art348_tochBoete : (art348 1).straf.geldboete = .geen ∧ (art348 1).maxima.geldboete = art23_maximum .misdrijf (.categorie .derde) := by
  decide

/-- Art. 349: de bijkomende straffen van titel XXVI. -/
@[artikel "349" 1, artikel "349" 2, artikel "349" 3]
def art349_bijkomend (a : Artikelnr) (inBeroepBegaan : Bool) : Bijkomend where
  beroep := inBeroepBegaan && TitelBoek2.XXVI.artikelen.bevat a
  rechten := if srs!"341, 343, 344".bevat a then rechten1_2_4 else []
  openbaarmaking := srs!"340 t/m 345".bevat a

/-- De strafbepalingen van titel XXVI. -/
def titelXXVI : List Strafbepaling :=
  [art340, art341_lid1, art341_lid2, art342, art343, art344_lid1, art344_lid2] ++ [1, 2, 3].map art344a ++ [1, 2, 3].map art344b ++
    [art345 1, art345 2, art347_lid1, art347_lid2, art348 1, art348 2]

end Wetgeving.WetboekVanStrafrecht
