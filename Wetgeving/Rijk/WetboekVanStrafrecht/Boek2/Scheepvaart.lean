import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Staat
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbaarGezag
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Vernieling

/-!
# Wetboek van Strafrecht, Boek 2, titel XXIX: scheepvaart- en luchtvaartmisdrijven (art. 381–415c)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

Art. 388, 389, 391–394, 398, 399 en 404 staan niet (meer) in de tekst. Wie schipper, opvarende of schepeling is, zegt art. 85
(`Boordrol`); art. 86 en 86a zeggen wat een Nederlands schip of luchtvaartuig is.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 381–385: zeeroof -/

/-- Art. 381 lid 1 onder 1°: de schipper of gezagvoerder van een roofschip. -/
@[artikel "381" 1]
def art381_schipper : Strafbepaling := strafbaar sr!"381" 1 (gevangenisOfBoete (jaar 12) .vijfde) 1
/-- Art. 381 lid 1 onder 2°: de schepeling of het bemanningslid. -/
@[artikel "381" 1]
def art381_schepeling : Strafbepaling := strafbaar sr!"381" 1 (gevangenisOfBoete (jaar 9) .vijfde) 2
/-- Art. 382: zeeroof met dodelijke afloop. -/
@[artikel "382"]
def art382 : Strafbepaling := strafbaar sr!"382" 0 (gevangenisOfBoete (jaar 15) .vijfde)
/-- Art. 383: een vaartuig voor zeeroof uitrusten. -/
@[artikel "383"]
def art383 : Strafbepaling := strafbaar sr!"383" 0 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Art. 384: meewerken aan verhuur, vervrachting of verzekering. -/
@[artikel "384"]
def art384 : Strafbepaling := strafbaar sr!"384" 0 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Art. 385 onder 1°: de schipper die een Nederlands vaartuig in de macht van zeerovers brengt. -/
@[artikel "385"]
def art385_schipper : Strafbepaling := strafbaar sr!"385" 0 (gevangenisOfBoete (jaar 12) .vijfde) 1
/-- Art. 385 onder 2°: een ander die dat doet. -/
@[artikel "385"]
def art385_ander : Strafbepaling := strafbaar sr!"385" 0 (gevangenisOfBoete (jaar 9) .vijfde) 2

/-- Wat iemand met zeeroof te maken heeft. -/
@[artikel "381", artikel "382", artikel "383", artikel "384", artikel "385"]
inductive Zeeroofrol where
  | schipperOfGezagvoerder
  | schepelingOfBemanning
  /-- Rust het vaartuig uit, voor eigen of vreemde rekening. -/
  | uitruster
  /-- Werkt mee aan verhuren, vervrachten of verzekeren. -/
  | verhuurderOfVerzekeraar
  deriving DecidableEq, Repr

/-- De machtiging waarmee het vaartuig vaart (art. 381 lid 1 en 2). -/
@[artikel "381" 1, artikel "381" 2]
inductive Kaperbrief where
  | geen
  | overschreden
  /-- Machtigingen van mogendheden die tegen elkaar oorlog voeren. -/
  | vanBeideKanten
  /-- Geldige machtiging van een oorlogvoerende mogendheid, of deel van een erkende oorlogsmarine. -/
  | geldig
  deriving DecidableEq, Repr

/-- Art. 381–384: welke bepaling geldt? `bestemming`: het vaartuig is bestemd of in gebruik voor geweld in open zee tegen andere
vaartuigen, of tegen personen of goederen daarop. Hier telt alleen echt geweld: art. 81, dat bewusteloos maken gelijkstelt, geldt
niet (art. 381 lid 3). Luchtvaartuigen staan gelijk (lid 4). `dodeEnDeelgenomen`: iemand op het aangevallen vaartuig kwam om, en
deze dader is schipper of nam aan het geweld deel. -/
@[artikel "381" 1, artikel "381" 2, artikel "381" 3, artikel "381" 4, artikel "382", artikel "383", artikel "384"]
def zeeroof_toepasselijk (r : Zeeroofrol) (bestemming weet : Bool) (k : Kaperbrief) (dodeEnDeelgenomen : Bool := false) :
    Option Strafbepaling :=
  (match r with
    | .schipperOfGezagvoerder => if dodeEnDeelgenomen then art382 else art381_schipper
    | .schepelingOfBemanning => if dodeEnDeelgenomen then art382 else art381_schepeling
    | .uitruster => art383
    | .verhuurderOfVerzekeraar => art384).als (bestemming && weet && k != Kaperbrief.geldig)

/-- Art. 385: welk onderdeel geldt? -/
@[artikel "385"]
def art385_toepasselijk (nederlandsVaartuig opzettelijkInMachtZeerovers schipper : Bool) : Option Strafbepaling :=
  (if schipper then art385_schipper else art385_ander).als (nederlandsVaartuig && opzettelijkInMachtZeerovers)

/-- **De reder die een roofschip uitrust, staat gelijk met de schipper; bij een dode blijft hij achter.** Art. 382 treft de
schipper en wie aan het geweld deelneemt. De uitruster blijft bij twaalf jaar, tenzij hij als deelnemer meetelt. -/
theorem zeeroof_uitruster (dode : Bool) : zeeroof_toepasselijk .uitruster true true .geen dode = some art383 ∧
    art383.straf = art381_schipper.straf ∧ art383.gevangenis < art382.gevangenis := by cases dode <;> decide

/-! ## Art. 385a–385d: kaping en geweld aan boord -/

/-- Art. 385a lid 1: een luchtvaartuig kapen. -/
@[artikel "385a" 1]
def art385a_lid1 : Strafbepaling := strafbaar sr!"385a" 1 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Art. 385a lid 2: met meer personen, na samenspanning, met zwaar letsel of om iemand van zijn vrijheid te beroven. -/
@[artikel "385a" 2]
def art385a_lid2 : Strafbepaling := strafbaar sr!"385a" 2 (gevangenisOfBoete (jaar 15) .vijfde)
/-- Art. 385a lid 3: met de dood als gevolg. -/
@[artikel "385a" 3]
def art385a_lid3 : Strafbepaling := strafbaar sr!"385a" 3 levenslangOfBoete
/-- Art. 385a lid 4: een vaartuig, installatie ter zee, bus, trein, ander openbaar vervoer of een vrachtwagen met gevaarlijke
lading kapen. -/
@[artikel "385a" 4]
def art385a_lid4 : Strafbepaling := strafbaar sr!"385a" 4 art385a_lid1.straf

/-- Wat wordt gekaapt. -/
@[artikel "385a" 1, artikel "385a" 4]
inductive Kapingsdoel where
  | luchtvaartuig
  | vaartuigOfInstallatieTerZee
  | openbaarVervoer
  | vrachtwagenGevaarlijkeLading
  /-- Een auto, of een vrachtwagen zonder gevaarlijke lading: geen kaping. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 385a: de feiten van een kaping. -/
@[artikel "385a"]
structure Kaping where
  doel : Kapingsdoel
  /-- Door geweld, bedreiging met geweld of vreesaanjaging in zijn macht gebracht of gehouden, of van de route gebracht. -/
  inMachtOfVanRoute : Bool := true
  tweeOfMeerPersonenOfSamenspanning : Bool := false
  oogmerkVrijheidsberoving : Bool := false
  gevolg : Letselgevolg := .geen
  deriving DecidableEq, Repr

/-- Art. 385a: welk lid geldt? Lid 4 verklaart "de straffen in het eerste lid bepaald" toepasselijk. De verzwaringen van lid 2
en 3 gelden daarom alleen voor een luchtvaartuig. -/
@[artikel "385a" 1, artikel "385a" 2, artikel "385a" 3, artikel "385a" 4]
def Kaping.toepasselijk (k : Kaping) : Option Strafbepaling :=
  if !k.inMachtOfVanRoute then none else match k.doel with
  | .anders => none
  | .luchtvaartuig => some (
      if k.gevolg == .dood then art385a_lid3
      else if k.tweeOfMeerPersonenOfSamenspanning || k.oogmerkVrijheidsberoving || k.gevolg == .zwaarLetsel then art385a_lid2
      else art385a_lid1)
  | _ => some art385a_lid4

/-- **De dodelijke kaping van een trein kost twaalf jaar, die van een vliegtuig levenslang.** Lid 4 verwijst alleen naar de
straffen van lid 1. Voor een trein, bus of schip moet een zwaardere straf uit een ander misdrijf komen, zoals doodslag of
gijzeling. -/
theorem kaping_trein : ({ doel := .openbaarVervoer, gevolg := .dood } : Kaping).toepasselijk.map (·.gevangenis) = some (jaar 12) ∧
    ({ doel := .luchtvaartuig, gevolg := .dood } : Kaping).toepasselijk.map (·.straf) = some levenslangOfBoete := by decide

/-- Art. 385b: een gevaarlijk voorwerp aan boord brengen of geweld aan boord plegen, met het onderdeel. -/
@[artikel "385b" 1]
def art385b (onderdeel : Nat) : Strafbepaling :=
  strafbaar sr!"385b" 1 (gevangenisOfBoete (match onderdeel with | 1 => jaar 9 | 2 => jaar 12 | _ => jaar 15) .vijfde) onderdeel
/-- Art. 385b: welk onderdeel geldt? Een vaartuig of installatie ter zee staat gelijk met een luchtvaartuig in vlucht (lid 2);
of het luchtvaartuig in vlucht is, zegt `Vlucht.inVlucht`. -/
@[artikel "385b" 1, artikel "385b" 2]
def art385b_toepasselijk (gevaarlijkVoorwerpAanBoordGebracht geweldTegenIemandAanBoord inVluchtOfVaartuig gevaarVeiligheidTeDuchten :
    Bool) (g : Letselgevolg) : Option Strafbepaling :=
  (match g with | .dood => art385b 3 | .zwaarLetsel => art385b 2 | _ => art385b 1).als
    ((gevaarlijkVoorwerpAanBoordGebracht || (geweldTegenIemandAanBoord && inVluchtOfVaartuig)) && gevaarVeiligheidTeDuchten)

/-- Art. 385c: gegevens doorgeven die, naar hij weet of ernstig moet vermoeden, onjuist zijn. -/
@[artikel "385c"]
def art385c : Strafbepaling := strafbaar sr!"385c" 0 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 385c: het gevaar moet een luchtvaartuig in vlucht of de veilige vaart van een vaartuig betreffen. -/
@[artikel "385c"]
def art385c_vervuld (opzettelijkDoorgegeven weetOfErnstigVermoedenOnjuist gevaarTeDuchten : Bool) : Bool :=
  opzettelijkDoorgegeven && weetOfErnstigVermoedenOnjuist && gevaarTeDuchten

/-- Art. 385d: geweld op een luchthaven, met het onderdeel. -/
@[artikel "385d"]
def art385d (onderdeel : Nat) : Strafbepaling :=
  strafbaar sr!"385d" 0 (gevangenisOfBoete (match onderdeel with | 1 => jaar 9 | 2 => jaar 12 | _ => jaar 15) .vijfde) onderdeel
/-- Art. 385d: welk onderdeel geldt? Onder 3° vraagt levensgevaar; gevaar voor zwaar letsel is daar niet genoeg. -/
@[artikel "385d"]
def art385d_toepasselijk (opzettelijkGeweldOpLuchthaven levensgevaarAnderen gevaarZwaarLetselAnderen : Bool) (g : Letselgevolg) :
    Option Strafbepaling :=
  let gevaar := levensgevaarAnderen || gevaarZwaarLetselAnderen
  (hoogsteTrede [(g == .dood && levensgevaarAnderen, art385d 3), (g == .zwaarLetsel && gevaar, art385d 2), (gevaar, art385d 1)]).bind
    (·.als opzettelijkGeweldOpLuchthaven)

/-- **Een dode weegt op een luchthaven soms minder dan een gewonde.** Als alleen zwaar letsel te duchten viel en het slachtoffer
toch overlijdt, past onder 3° niet, en onder 2° vraagt letsel. Interpretatiekeuze: de dood telt hier niet als zwaar lichamelijk
letsel; telt men haar mee, dan geldt twaalf jaar in plaats van negen. -/
theorem art385d_doodZonderLevensgevaar : art385d_toepasselijk true false true .dood = some (art385d 1) ∧
    art385d_toepasselijk true false true .zwaarLetsel = some (art385d 2) := by decide

/-! ## Art. 386–390: schip en verklaringen -/

/-- Art. 386: de opvarende die zich van het schip meester maakt. -/
@[artikel "386"]
def art386 : Strafbepaling := strafbaar sr!"386" 0 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 387: de schipper die het schip aan de eigenaar onttrekt en zelf gebruikt. -/
@[artikel "387"]
def art387 : Strafbepaling := strafbaar sr!"387" 0 (gevangenisOfBoete (jaar 7 + maand 6) .vijfde)
/-- Art. 386 en 387: welke bepaling geldt? De schipper is geen opvarende en valt dus niet onder art. 386. -/
@[artikel "386", artikel "387"]
def scheepsroof_toepasselijk (r : Boordrol) (nederlandsSchip wederrechtelijkMeester onttrokkenAanEigenaar teneigenBateGebruikt :
    Bool) : Option Strafbepaling :=
  art386.als (r.opvarende && nederlandsSchip && wederrechtelijkMeester) <|>
    art387.als (r == .schipper && nederlandsSchip && onttrokkenAanEigenaar && teneigenBateGebruikt)

/-- **Met geweld een schip overnemen kost het dubbele van muiten zonder geweld.** Art. 386 vraagt geen geweld en stelt zes jaar;
met geweld geldt ook art. 385a lid 4, met twaalf. -/
theorem scheepsroof_kaping : art385a_lid4.gevangenis = 2 * art386.gevangenis := by decide

/-- Art. 389bis lid 1: de schipper die een valse scheepsverklaring laat opmaken. -/
@[artikel "389bis" 1]
def art389bis_lid1 : Strafbepaling := strafbaar sr!"389bis" 1 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 389bis lid 2: schepelingen die meewerken. -/
@[artikel "389bis" 2]
def art389bis_lid2 : Strafbepaling := strafbaar sr!"389bis" 2 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 389bis: welk lid geldt? Lid 2 eist zelf niet dat het vaartuig Nederlands is, maar bouwt voort op lid 1.
Interpretatiekeuze: de eis geldt voor beide leden. -/
@[artikel "389bis" 1, artikel "389bis" 2]
def art389bis_toepasselijk (r : Boordrol) (nederlandsVaartuig weetOnwaar : Bool) : Option Strafbepaling :=
  art389bis_lid1.als (r == .schipper && nederlandsVaartuig && weetOnwaar) <|>
    art389bis_lid2.als (r.schepeling && nederlandsVaartuig && weetOnwaar)

/-- Art. 389ter: een valse verklaring bij de teboekstelling van een schip of luchtvaartuig. -/
@[artikel "389ter"]
def art389ter : Strafbepaling := strafbaar sr!"389ter" 0 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 389ter: `voorschriftBoek8`: de verklaring voldoet aan art. 8:194 lid 4, 8:784 lid 5, 8:786 lid 1 onder a ten derde of
8:1303 lid 4 BW. -/
@[artikel "389ter"]
def art389ter_vervuld (voorschriftBoek8 overgelegd weetOnwaar : Bool) : Bool := voorschriftBoek8 && overgelegd && weetOnwaar

/-- Art. 390: de schipper die zich tijdens de reis aan het voeren van het vaartuig onttrekt. -/
@[artikel "390"]
def art390 : Strafbepaling := strafbaar sr!"390" 0 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 390: er moet werkelijk gevaar zijn voor opvarenden, vaartuig of zaken. -/
@[artikel "390"]
def art390_vervuld (r : Boordrol) (nederlandsVaartuig tijdensReis opzettelijkOnttrokken inGevaarGebracht : Bool) : Bool :=
  r == .schipper && nederlandsVaartuig && tijdensReis && opzettelijkOnttrokken && inGevaarGebracht

/-! ## Art. 395–401: insubordinatie en muiterij -/

/-- Art. 395 lid 1: insubordinatie. -/
@[artikel "395" 1]
def art395_lid1 : Strafbepaling := strafbaar sr!"395" 1 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 395 lid 2 onder 1°: met letsel. -/
@[artikel "395" 2]
def art395_onder1 : Strafbepaling := strafbaar sr!"395" 2 (gevangenisOfBoete (jaar 3) .vierde) 1
/-- Art. 395 lid 2 onder 2°: met zwaar letsel. -/
@[artikel "395" 2]
def art395_onder2 : Strafbepaling := strafbaar sr!"395" 2 (gevangenisOfBoete (jaar 7 + maand 6) .vijfde) 2
/-- Art. 395 lid 2 onder 3°: met de dood. -/
@[artikel "395" 2]
def art395_onder3 : Strafbepaling := strafbaar sr!"395" 2 (gevangenisOfBoete (jaar 12) .vijfde) 3
/-- Art. 396 lid 1: muiterij: insubordinatie door twee of meer verenigde personen. -/
@[artikel "396" 1]
def art396_lid1 : Strafbepaling := strafbaar sr!"396" 1 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 396 lid 2 onder 1°: met letsel. -/
@[artikel "396" 2]
def art396_onder1 : Strafbepaling := strafbaar sr!"396" 2 (gevangenisOfBoete (jaar 7 + maand 6) .vijfde) 1
/-- Art. 396 lid 2 onder 2°: met zwaar letsel. -/
@[artikel "396" 2]
def art396_onder2 : Strafbepaling := strafbaar sr!"396" 2 (gevangenisOfBoete (jaar 12) .vijfde) 2
/-- Art. 396 lid 2 onder 3°: met de dood. -/
@[artikel "396" 2]
def art396_onder3 : Strafbepaling := strafbaar sr!"396" 2 (gevangenisOfBoete (jaar 15) .vijfde) 3
/-- Art. 397: tot muiterij opruien. -/
@[artikel "397"]
def art397 : Strafbepaling := strafbaar sr!"397" 0 (gevangenisOfBoete (jaar 5) .vierde)
/-- Art. 400 lid 1: ongehoorzaamheid en nalaten te helpen of te waarschuwen, met het onderdeel. -/
@[artikel "400" 1]
def art400 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"400" 1 (gevangenisOfBoete (maand 6) .derde) onderdeel

/-- Insubordinatie (art. 395). -/
@[artikel "395" 1, artikel "396" 1]
structure Insubordinatie where
  dader : Boordrol
  /-- Tegen de schipper; anders: tegen een meerdere in rang. -/
  tegenSchipper : Bool := true
  nederlandsSchipOfZeevissersschip : Bool := true
  /-- Feitelijk aangerand, met geweld of bedreiging verzet, of opzettelijk van zijn vrijheid van handelen beroofd. -/
  gedraging : Bool := true
  verenigdePersonen : Nat := 1
  /-- Het gevolg van wat deze dader zelf deed (art. 396 lid 2). -/
  gevolg : Letselgevolg := .geen
  deriving DecidableEq, Repr

/-- Art. 395 en 396: welke bepaling geldt? Een passagier kan alleen tegen de schipper insubordinatie plegen. Art. 401 verhoogt
de straf voor een scheepsofficier. -/
@[artikel "395" 1, artikel "395" 2, artikel "396" 1, artikel "396" 2, artikel "401"]
def Insubordinatie.toepasselijk (i : Insubordinatie) : Option Strafbepaling :=
  let b := match decide (2 ≤ i.verenigdePersonen), i.gevolg with
    | false, .geen => art395_lid1 | false, .letsel => art395_onder1 | false, .zwaarLetsel => art395_onder2 | false, .dood => art395_onder3
    | true, .geen => art396_lid1 | true, .letsel => art396_onder1 | true, .zwaarLetsel => art396_onder2 | true, .dood => art396_onder3
  (b.derdeHogerAls (i.dader == .scheepsofficier)).als
    (i.nederlandsSchipOfZeevissersschip && i.gedraging && if i.tegenSchipper then i.dader.opvarende else i.dader.schepeling)

/-- **Samen is een klein verzet drie keer zo zwaar, een dodelijk nauwelijks.** Muiterij stelt zes jaar tegen twee voor een
enkeling; bij een dode is het verschil vijftien tegen twaalf. -/
theorem muiterij_verhouding : art396_lid1.gevangenis = 3 * art395_lid1.gevangenis ∧
    4 * art396_onder3.gevangenis = 5 * art395_onder3.gevangenis := by decide

/-- **De scheepsofficier kan boven de vijftien jaar uitkomen.** De verhoging met een derde
brengt dodelijke muiterij op twintig jaar. -/
theorem muiterij_officier : ({ dader := .scheepsofficier, verenigdePersonen := 2, gevolg := .dood } : Insubordinatie).toepasselijk.map
    (·.gevangenis) = some (jaar 20) := by decide

/-- Art. 397: de bestanddelen. -/
@[artikel "397"]
def art397_vervuld (aanBoordNederlandsSchipOfZeevissersschip ruitOpTotMuiterijOpDatSchip : Bool) : Bool :=
  aanBoordNederlandsSchipOfZeevissersschip && ruitOpTotMuiterijOpDatSchip

/-- Art. 400: wat een opvarende doet of nalaat. -/
@[artikel "400" 1]
structure Boordplichtfeiten where
  dader : Boordrol
  nederlandsVaartuig : Bool := true
  /-- 1°: opzettelijk een veiligheidsbevel van de schipper genegeerd. -/
  veiligheidsbevelGenegeerd : Bool := false
  /-- 2°: de van zijn vrijheid beroofde schipper niet naar vermogen geholpen. -/
  schipperNietGeholpen : Bool := false
  /-- 3°: een voornemen tot insubordinatie opzettelijk niet tijdig gemeld. -/
  voornemenVerzwegen : Bool := false
  /-- Lid 2: de insubordinatie is ook gevolgd. -/
  insubordinatieGevolgd : Bool := false
  /-- 4°: opzettelijk een bevel voor orde en tucht genegeerd. -/
  ordebevelGenegeerd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 400: welk onderdeel geldt? Onder 4° geldt niet voor schepelingen. -/
@[artikel "400" 1, artikel "400" 2, artikel "401"]
def Boordplichtfeiten.toepasselijk (f : Boordplichtfeiten) : Option Strafbepaling :=
  ((art400 1).als f.veiligheidsbevelGenegeerd <|> (art400 2).als f.schipperNietGeholpen <|>
    (art400 3).als (f.voornemenVerzwegen && f.insubordinatieGevolgd) <|>
    (art400 4).als (f.ordebevelGenegeerd && !f.dader.schepeling)).bind fun b =>
      (b.derdeHogerAls (f.dader == .scheepsofficier)).als (f.dader.opvarende && f.nederlandsVaartuig)

/-- **De passagier die een ordebevel negeert, is strafbaar; de matroos niet.** Onder 4° zondert schepelingen uit. Voor hen blijven
tuchtmaatregelen en, bij gevaar, onder 1° over. -/
theorem art400_schepeling : ({ dader := .scheepsgezel, ordebevelGenegeerd := true } : Boordplichtfeiten).toepasselijk = none ∧
    ({ dader := .passagier, ordebevelGenegeerd := true } : Boordplichtfeiten).toepasselijk = some (art400 4) := by decide

/-- Art. 401: de artikelen waarvan de straf voor een scheepsofficier met een derde stijgt. -/
@[artikel "401"]
def art401 (r : Boordrol) (b : Strafbepaling) : Strafbepaling :=
  b.derdeHogerAls (r == .scheepsofficier && srs!"386, 395 t/m 397, 400".bevat b.plaats.artikel)

/-! ## Art. 402–414: plichten van de schipper -/

/-- Art. 402: de schipper die het schip, de lading of de papieren misbruikt om zich te bevoordelen. -/
@[artikel "402"]
def art402 : Strafbepaling := strafbaar sr!"402" 0 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 403: van koers veranderen om zich te bevoordelen. -/
@[artikel "403"]
def art403 : Strafbepaling := strafbaar sr!"403" 0 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 402 en 403: welke bepaling geldt? Het misbruik van art. 402: verkoop van schip, lading of voorraad, geld opnemen of
verpanden, verdichte kosten, geen dagboeken bijhouden of de scheepspapieren niet redden. -/
@[artikel "402", artikel "403"]
def schippersbedrog_toepasselijk (schipperNederlandsSchip oogmerkBevoordelenOfBedekken misbruik koersGewijzigd : Bool) :
    Option Strafbepaling :=
  art402.als (schipperNederlandsSchip && oogmerkBevoordelenOfBedekken && misbruik) <|>
    art403.als (schipperNederlandsSchip && oogmerkBevoordelenOfBedekken && koersGewijzigd)

/-- Art. 405 lid 1: de schipper die opbrenging of aanhouding riskeert. -/
@[artikel "405" 1]
def art405_lid1 : Strafbepaling := strafbaar sr!"405" 1 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 405 lid 2: de opvarende die dat doet. -/
@[artikel "405" 2]
def art405_lid2 : Strafbepaling := strafbaar sr!"405" 2 (gevangenisOfBoete (maand 9) .derde)
/-- Art. 405: welk lid geldt? De schipper is ook strafbaar als hij het gedoogt; hij moet dan buiten voorkennis van de eigenaar
handelen, de opvarende buiten voorkennis van de schipper. -/
@[artikel "405" 1, artikel "405" 2]
def art405_toepasselijk (r : Boordrol) (nederlandsVaartuig noodzaak voorkennis weetVanRisico pleegt gedoogt : Bool) :
    Option Strafbepaling :=
  art405_lid1.als (r == .schipper && nederlandsVaartuig && !noodzaak && !voorkennis && weetVanRisico && (pleegt || gedoogt)) <|>
    art405_lid2.als (r.opvarende && nederlandsVaartuig && !noodzaak && !voorkennis && weetVanRisico && pleegt)

/-- Art. 406: een opvarende niet geven waarop hij recht heeft. -/
@[artikel "406"]
def art406 : Strafbepaling := strafbaar sr!"406" 0 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 406: de bestanddelen. -/
@[artikel "406"]
def art406_vervuld (schipperNederlandsSchip opzet noodzaak verschuldigdeNietVerschaft : Bool) : Bool :=
  schipperNederlandsSchip && opzet && !noodzaak && verschuldigdeNietVerschaft
/-- Art. 407: goederen werpen. -/
@[artikel "407"]
def art407 : Strafbepaling := strafbaar sr!"407" 0 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 407: buiten noodzaak, of in strijd met een wettelijk voorschrift. -/
@[artikel "407"]
def art407_vervuld (schipperNederlandsSchip opzettelijkGeworpen noodzaak strijdMetVoorschrift : Bool) : Bool :=
  schipperNederlandsSchip && opzettelijkGeworpen && (!noodzaak || strijdMetVoorschrift)
/-- Art. 408: zaken aan boord vernielen. -/
@[artikel "408"]
def art408 : Strafbepaling := strafbaar sr!"408" 0 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 408: de bestanddelen. -/
@[artikel "408"]
def art408_vervuld (zakenAanBoord opzettelijkEnWederrechtelijk vernieldOfBeschadigd : Bool) : Bool :=
  zakenAanBoord && opzettelijkEnWederrechtelijk && vernieldOfBeschadigd

/-- **Zaken op een schip vernielen valt al onder art. 350, met dezelfde straf.** Art. 408 voegt alleen de zaak toe die niet van een
ander is. Omgekeerd is de lading van een schip in art. 352 met vier jaar beschermd, twee keer zoveel als in art. 408; als
bijzondere bepaling zou art. 408 dan juist verlichten. -/
theorem art408_naast350 : art408.straf = art350_lid1.straf ∧ art352.gevangenis = 2 * art408.gevangenis := by decide

/-- Art. 409: de vlag van het Koninkrijk voeren zonder recht. -/
@[artikel "409"]
def art409 : Strafbepaling := strafbaar sr!"409" 0 (gevangenisOfBoete (jaar 1) .derde)
/-- Een schip onder de vlag van het Koninkrijk (art. 409). -/
@[artikel "409"]
structure Vlagvoering where
  schipper : Bool := true
  voertVlagKoninkrijk : Bool := true
  /-- Voor Nederland geldende rechtsregels geven het schip recht op de vlag. -/
  gerechtigd : Bool
  weetNietGerechtigd : Bool
  deriving DecidableEq, Repr

/-- Art. 409 zoals bedoeld: de schipper voert de vlag terwijl het schip er volgens de regels geen recht op heeft, en weet dat. -/
@[artikel "409"]
def Vlagvoering.vervuld (v : Vlagvoering) : Bool := v.schipper && v.voertVlagKoninkrijk && !v.gerechtigd && v.weetNietGerechtigd

/-- Art. 409 naar de letter: de schipper "die op grond van voor Nederland geldende rechtsregels de vlag van het Koninkrijk voert, wetende dat hij
daartoe niet gerechtigd is". Weten kan men alleen wat zo is. -/
@[artikel "409"]
def Vlagvoering.letterlijk (v : Vlagvoering) : Bool :=
  v.schipper && v.voertVlagKoninkrijk && v.gerechtigd && (v.weetNietGerechtigd && !v.gerechtigd)

/-- **Naar de letter kan niemand art. 409 nog overtreden.** Sinds 1 juli 2025 moet de schipper de vlag voeren op grond van de regels, en
tegelijk weten dat hij dat niet mag. Wij lezen "in strijd met" waar "op grond van" staat. -/
theorem art409_letterlijkLeeg (v : Vlagvoering) : v.letterlijk = false ∧
    ({ gerechtigd := false, weetNietGerechtigd := true } : Vlagvoering).vervuld = true := by
  refine ⟨?_, by decide⟩
  cases h : v.gerechtigd <;> simp [Vlagvoering.letterlijk, h]
/-- Art. 410: zich voordoen als Nederlands oorlogsvaartuig of dienstdoend loodsvaartuig. -/
@[artikel "410"]
def art410 : Strafbepaling := strafbaar sr!"410" 0 (gevangenisOfBoete (maand 3) .tweede)
/-- Art. 410: de bestanddelen. -/
@[artikel "410"]
def art410_vervuld (schipper opzet schijnOorlogsvaartuig schijnLoodsvaartuigInNederland : Bool) : Bool :=
  schipper && opzet && (schijnOorlogsvaartuig || schijnLoodsvaartuigInNederland)
/-- Art. 411: onbevoegd als schipper, stuurman of machinist optreden. -/
@[artikel "411"]
def art411 : Strafbepaling := strafbaar sr!"411" 0 (gevangenisOfBoete (maand 6) .derde)
/-- Art. 411: de bestanddelen. -/
@[artikel "411"]
def art411_vervuld (nederlandsVaartuig treedtOpAlsSchipperStuurmanOfMachinist noodzaak weetOnbevoegd : Bool) : Bool :=
  nederlandsVaartuig && treedtOpAlsSchipperStuurmanOfMachinist && !noodzaak && weetOnbevoegd
/-- Art. 412: weigeren een beklaagde of veroordeelde aan boord te nemen. -/
@[artikel "412"]
def art412 : Strafbepaling := strafbaar sr!"412" 0 (gevangenisOfBoete (maand 3) .tweede)
/-- Art. 412: de bestanddelen. -/
@[artikel "412"]
def art412_vervuld (schipperNederlandsSchip wettelijkeVordering weigert geldigeReden : Bool) : Bool :=
  schipperNederlandsSchip && wettelijkeVordering && weigert && !geldigeReden
/-- Art. 413 lid 1: een aan boord genomen beklaagde of veroordeelde opzettelijk laten ontsnappen. -/
@[artikel "413" 1]
def art413_lid1 : Strafbepaling := strafbaar sr!"413" 1 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 413 lid 2: door schuld. -/
@[artikel "413" 2]
def art413_lid2 : Strafbepaling := strafbaar sr!"413" 2 (hechtenisOfBoete (.maanden 2) .tweede)
/-- Art. 413: welk lid geldt? -/
@[artikel "413" 1, artikel "413" 2]
def art413_toepasselijk (schipperNederlandsSchip opVorderingAanBoord ontsnaptOfBevrijd : Bool) (s : Schuld) : Option Strafbepaling :=
  let f := schipperNederlandsSchip && opVorderingAanBoord && ontsnaptOfBevrijd
  art413_lid1.als (f && s == .opzet) <|> art413_lid2.als (f && s == .schuld)

/-- **Weigeren is veel goedkoper dan laten ontsnappen.** De schipper die de gevangene niet meeneemt, riskeert drie maanden; wie hem
meeneemt en laat gaan, drie jaar. -/
theorem schipper_gevangene : art413_lid1.gevangenis = 12 * art412.gevangenis := by decide

/-- Art. 414: de schipper die zijn plicht tot hulpverlening op zee niet nakomt. -/
@[artikel "414"]
def art414 : Strafbepaling := strafbaar sr!"414" 0 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 414: `hulpplicht`: de plicht van art. 358a lid 1 of 785 van het Wetboek van Koophandel rust op hem. -/
@[artikel "414"]
def art414_vervuld (schipper hulpplicht opzettelijkNietNagekomen : Bool) : Bool := schipper && hulpplicht && opzettelijkNietNagekomen

/-- Art. 415: ontzetting bij titel XXIX. -/
@[artikel "415"]
def art415_bijkomend (a : Artikelnr) : Bijkomend :=
  if srs!"381 t/m 387, 402, 403".bevat a then { rechten := rechten1_2_4 } else {}

/-! ## Art. 415a–415c: terroristisch oogmerk -/

/-- Art. 415a: de verzwaarde straf van art. 385a–385d bij een terroristisch oogmerk. -/
@[artikel "415a"]
def art415a (o : Oogmerk) (b : Strafbepaling) : Strafbepaling :=
  if o.terroristisch && srs!"385a t/m 385d".bevat b.plaats.artikel then strafbaar sr!"415a" 0 b.straf.terroristischVerzwaard else b

/-- **Bij een terroristische kaping loopt het verschil tussen trein en vliegtuig op.** Met een groep kapers staat op het vliegtuig
levenslang, op de trein achttien jaar. -/
theorem kaping_terroristisch :
    let straf (d : Kapingsdoel) := ({ doel := d, tweeOfMeerPersonenOfSamenspanning := true } : Kaping).toepasselijk.map
      fun b => (art415a { vreesAanjagen := true } b).straf
    straf .luchtvaartuig = some levenslangOfBoete ∧ straf .openbaarVervoer = some (gevangenisOfBoete (jaar 18) .vijfde) := by decide

/-- Art. 415b lid 1: samenspanning tot art. 385a, 385b of 385d met terroristisch oogmerk. -/
@[artikel "415b" 1]
def art415b_lid1 : Strafbepaling := strafbaar sr!"415b" 1 (gevangenisOfBoete (jaar 10) .vijfde)
/-- Art. 415b lid 2: de voorbereidingshandelingen van art. 96 lid 2. -/
@[artikel "415b" 2]
def art415b_lid2 : Strafbepaling := strafbaar sr!"415b" 2 art415b_lid1.straf
/-- Art. 415b: welk lid geldt? -/
@[artikel "415b" 1, artikel "415b" 2]
def art415b_toepasselijk (o : Oogmerk) (tot : Artikelnr) (samenspanning : Bool) (h : Option Voorbereidingshandeling) :
    Option Strafbepaling :=
  if o.terroristisch && srs!"385a, 385b, 385d".bevat tot then
    art415b_lid1.als samenspanning <|> art415b_lid2.als (h.any (·.strafbaar true))
  else none

/-- Art. 415c: ontzetting van het kiesrecht. -/
@[artikel "415c"]
def art415c_bijkomend (p : Wetsplaats) (o : Oogmerk) : Bijkomend :=
  if p.artikel == sr!"415b" || (srs!"385a t/m 385d, 415a".bevat p.artikel && o.terroristisch) then { rechten := [.kiesrecht] } else {}

/-- De strafbepalingen van titel XXIX. -/
def titelXXIX : List Strafbepaling :=
  [art381_schipper, art381_schepeling, art382, art383, art384, art385_schipper, art385_ander, art385a_lid1, art385a_lid2, art385a_lid3,
   art385a_lid4, art385b 1, art385b 2, art385b 3, art385c, art385d 1, art385d 2, art385d 3, art386, art387, art389bis_lid1,
   art389bis_lid2, art389ter, art390, art395_lid1, art395_onder1, art395_onder2, art395_onder3, art396_lid1, art396_onder1,
   art396_onder2, art396_onder3, art397, art400 1, art400 2, art400 3, art400 4, art402, art403, art405_lid1, art405_lid2, art406,
   art407, art408, art409, art410, art411, art412, art413_lid1, art413_lid2, art414, art415b_lid1, art415b_lid2]

end Wetgeving.WetboekVanStrafrecht
