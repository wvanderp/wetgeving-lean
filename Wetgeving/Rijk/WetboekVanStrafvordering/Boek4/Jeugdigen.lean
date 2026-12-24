import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.SchorsingVoorlopigeHechtenis
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Politierechter
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek4.Leeftijdsgrens

/-!
# Wetboek van Strafvordering, Boek 4, titel II en IIa: jeugdigen en verdachten met een stoornis (art. 487–509d)

De ondergrens van twaalf jaar (art. 486) staat in `Boek4.Leeftijdsgrens`.

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (maand jaar)

/-! ## Onder de twaalf (art. 487) -/

/-- De bevoegdheden die art. 487 lid 1 ook tegen een kind onder de twaalf toestaat. -/
@[artikel "487" 1]
inductive BevoegdheidKind where
  /-- Art. 52–55b, 56 en 56a: staande houden, aanhouden, fouilleren, ophouden. -/
  | aanhoudenEnOphouden
  /-- Art. 95–102: beslag en doorzoeken. -/
  | beslag
  /-- Art. 118, 119, 552a en 552d–552g, en 116–117a. -/
  | beslagbeheerEnBeklag
  | inverzekeringstelling
  | vervolging
  deriving DecidableEq, Repr

@[artikel "487" 1, artikel "487" 3]
def BevoegdheidKind.toegestaan : BevoegdheidKind → Bool
  | .aanhoudenEnOphouden | .beslag | .beslagbeheerEnBeklag => true
  | .inverzekeringstelling | .vervolging => false

/-- Art. 487 lid 2: een kind mag hoogstens zes uur worden opgehouden, ook bij een zwaar misdrijf (minuten). -/
@[artikel "487" 2]
def art487_maximum : Nat := uur 6

/-- **Een elfjarige kan niet worden vervolgd maar wel aangehouden en doorzocht**, en zes uur vastgehouden. -/
theorem art487_elfjarige : art486_vervolgbaar 11 = false ∧ BevoegdheidKind.aanhoudenEnOphouden.toegestaan = true ∧ art487_maximum = 360 := by decide

/-! ## Onder de achttien: algemeen en verhoor (art. 488–492) -/

/-- Art. 488: geldt deze afdeling? Voor wie bij het feit jonger was dan achttien, ook als hij nu ouder is; de regels over ouders alleen zolang hij
minderjarig is. -/
@[artikel "488" 1, artikel "488" 2, artikel "488" 3]
def art488_geldt (leeftijdBijFeit leeftijdNu : Nat) (regelOverOuders : Bool) : Bool :=
  decide (leeftijdBijFeit < 18) && (!regelOverOuders || decide (leeftijdNu < 18))

/-- Art. 488a: conservatoir beslag bij een jeugdige kan alleen bij een misdrijf met geldboete van de vierde categorie. -/
@[artikel "488a"]
def art488a_beslag (feit : Feit) : Bool := feit.boeteVan 4

/-- Wanneer de jeugdige zijn rechten hoort (art. 488aa). -/
@[artikel "488aa" 1, artikel "488aa" 2, artikel "488aa" 3, artikel "488aa" 4]
inductive Jeugdmoment where
  | aanhouding
  | oproepingStrafbeschikking
  | oproepingGevangenhouding
  | dagvaarding
  deriving DecidableEq, Repr

/-- Rechten waarover de jeugdige wordt ingelicht. -/
@[artikel "488aa" 1, artikel "488aa" 3, artikel "488aa" 4]
inductive Jeugdrecht where
  | kennisgevingOuders
  | begeleiding
  | opnameVerhoor
  | medischOnderzoek
  | persoonlijkheidsadvies
  | korteHechtenisEnSchorsing
  | periodiekeToetsing
  | gescheidenVanVolwassenen
  | verschijningsplicht
  | geslotenDeuren
  deriving DecidableEq, Repr

/-- Art. 488aa: welk recht op welk moment, in eenvoudige en zo nodig vertaalde woorden (lid 5). -/
@[artikel "488aa" 1, artikel "488aa" 2, artikel "488aa" 3, artikel "488aa" 4, artikel "488aa" 5]
def Jeugdrecht.meedelenBij : Jeugdrecht → Jeugdmoment → Bool
  | .begeleiding, _ => true
  | .kennisgevingOuders, m | .opnameVerhoor, m | .medischOnderzoek, m | .persoonlijkheidsadvies, m => m == .aanhouding
  | .korteHechtenisEnSchorsing, m | .periodiekeToetsing, m | .gescheidenVanVolwassenen, m => m == .oproepingGevangenhouding
  | .verschijningsplicht, m | .geslotenDeuren, m => m == .dagvaarding

/-- Art. 488ab lid 1–3 en 491a lid 3: begeleiding bij het verhoor weigeren kan als het niet in zijn belang is of het onderzoek schaadt; bij de politie
met toestemming van de officier. -/
@[artikel "488ab" 1, artikel "488ab" 2, artikel "488ab" 3, artikel "491a" 1, artikel "491a" 2, artikel "491a" 3]
def art488ab_weigeren (nietInBelangVerdachte onderzoekVerzetZich toestemmingOfficier : Bool) : Bool :=
  (nietInBelangVerdachte || onderzoekVerzetZich) && toestemmingOfficier

/-- Art. 488ac: opnemen als de ernst van het misdrijf of de persoonlijkheid daartoe aanleiding geeft. -/
@[artikel "488ac"]
def art488ac_opnemen (ernst persoonlijkheid : Bool) : Bool := ernst || persoonlijkheid

/-- Wie hoort dat de jeugdige vastzit (art. 488b). -/
@[artikel "488b" 1, artikel "488b" 3]
inductive Ingelichte where
  | ouders
  | vertrouwenspersoon
  | raadVoorDeKinderbescherming
  deriving DecidableEq, Repr

/-- Art. 488b lid 1–4: de ouders, tenzij dat zijn belang schaadt of zij onbereikbaar zijn; dan een vertrouwenspersoon, en anders de raad. -/
@[artikel "488b" 1, artikel "488b" 2, artikel "488b" 3, artikel "488b" 4]
def art488b_inlichten (strijdigMetBelang oudersOnbereikbaar heeftVertrouwenspersoon : Bool) : Ingelichte :=
  if !strijdigMetBelang && !oudersOnbereikbaar then .ouders
  else if heeftVertrouwenspersoon then .vertrouwenspersoon else .raadVoorDeKinderbescherming

/-- Art. 489: na aanhouding wijst de raad voor rechtsbijstand meteen een raadsman aan, tenzij een gekozen raadsman tijdig komt. Afstand (art. 28a) kan
niet. Ophouden kan op elke geschikte plaats. -/
@[artikel "489" 1, artikel "489" 2, artikel "489" 3]
def art489_raadsmanAangewezen (gekozenRaadsmanTijdig : Bool) (_wilAfstandDoen : Bool) : Bool := !gekozenRaadsmanTijdig

/-- **Een minderjarige kan geen afstand doen van zijn raadsman bij het verhoor**: zijn wens telt niet. -/
theorem art489_geenAfstand (g : Bool) : art489_raadsmanAangewezen g true = art489_raadsmanAangewezen g false := rfl

/-- Art. 489a: medisch onderzoek op bevel van de hulpofficier, ambtshalve of op verzoek; de uitkomst kan het verhoor uitstellen. Weigeren wordt
gemotiveerd in het proces-verbaal. -/
@[artikel "489a" 1, artikel "489a" 2, artikel "489a" 3, artikel "489a" 4]
def art489a_uitstellen (onderzocht uitkomstGeeftAanleiding : Bool) : Bool := onderzocht && uitkomstGeeftAanleiding

/-- Art. 490: de raad voor de kinderbescherming hoort van de inverzekeringstelling en rapporteert; de officier leest dat voor hij bewaring vordert. Ouders
mogen vrij op bezoek (art. 45), binnen regels van een AMvB. -/
@[artikel "490" 1, artikel "490" 2, artikel "490" 3]
def art490_bewaringVorderen (rapportBeschikbaar gelezen : Bool) : Bool := !rapportBeschikbaar || gelezen

/-- Art. 491 lid 2: horen vóór een strafbeschikking voor een misdrijf bij een taakstraf boven de twintig uur of een betaling boven € 115. -/
@[artikel "491" 2]
def art491_horen (misdrijf : Bool) (taakstrafUren betaling : Nat) : Bool := misdrijf && (decide (20 < taakstrafUren) || decide (115 < betaling))

/-- **De grens voor een raadsman ligt voor een jeugdige op € 115, voor een volwassene op € 2000.** -/
theorem art491_lagereGrens : art491_horen true 0 116 = true ∧ art257c_raadsmanVereist 116 = false := by decide

/-- Art. 491 lid 1, 3 en 4: een raadsman bij vervolging voor de rechtbank anders dan de kantonrechter, en bij bepaalde verhoren over de
tenuitvoerlegging. -/
@[artikel "491" 1, artikel "491" 3, artikel "491" 4]
def art491_raadsman (heeftRaadsman kantonrechter strafbeschikking : Bool) : Bool := !heeftRaadsman && !kantonrechter && !strafbeschikking

/-! ## Voorlopige hechtenis en advies (art. 492–494b) -/

/-- Art. 492 en 493 lid 1 en 7: de kinderrechter beslist; zo kort mogelijk, en steeds nagaan of schorsing kan, met oog voor leeftijd en
persoonlijkheid. -/
@[artikel "492", artikel "493" 1, artikel "493" 2, artikel "493" 7]
def art493_schorsingOnderzocht (nagegaanOfSchorsingKan : Bool) : Bool := nagegaanOfSchorsingKan

/-- Art. 493 lid 3: elke geschikte plaats, ook alleen 's nachts. -/
@[artikel "493" 3]
def art493_plaats (geschikt : Bool) : Bool := geschikt

/-- Art. 493 lid 4: gevangenhouding van meer dan dertig dagen vraagt dat de rechtbank de jeugdige heeft gehoord. -/
@[artikel "493" 4, artikel "493a" 1, artikel "493a" 2]
def art493_gevangenhouding (dagen : Nat) (gehoord : Bool) : Bool := decide (dagen ≤ 90) && (gehoord || decide (dagen ≤ 30))

/-- Art. 493 lid 5 en 6: schorsen met de voorwaarden van art. 80; bijzondere voorwaarden na advies van de raad en met instemming. -/
@[artikel "493" 5, artikel "493" 6]
def art493_bijzondereVoorwaarde (adviesRaad instemming : Bool) : Bool := adviesRaad && instemming

/-- Art. 494 en 494a: de officier vraagt de raad om advies, tenzij hij meteen onvoorwaardelijk afziet; bij kantonrechter of strafbeschikking mag hij.
Een advies van minder dan een jaar vóór de inverzekeringstelling kan volstaan (in dagen). -/
@[artikel "494" 1, artikel "494" 2, artikel "494" 3, artikel "494" 4, artikel "494a" 1, artikel "494a" 2, artikel "494a" 3, artikel "494a" 4]
def art494a_nieuwAdvies (zietMeteenAf kantonOfStrafbeschikking : Bool) (dagenSindsVorigAdvies : Option Nat) : Bool :=
  !zietMeteenAf && !kantonOfStrafbeschikking && !dagenSindsVorigAdvies.any (fun d => decide (d ≤ 365))

/-- Art. 494b: strafbeschikking en vonnis zeggen wat met het advies is gedaan. -/
@[artikel "494b" 1, artikel "494b" 2]
def art494b_verantwoord (adviesUitgebracht verantwoord : Bool) : Bool := !adviesUitgebracht || verantwoord

/-! ## Het rechtsgeding (art. 495–503) -/

/-- Wat telt voor de keuze tussen kinderrechter en meervoudige kamer (art. 495 lid 2 en 499 lid 2). -/
@[artikel "495" 1, artikel "495" 2, artikel "499" 2]
structure Jeugdzaak where
  /-- a: plaatsing in een inrichting voor jeugdigen (art. 77s Sr). -/
  pij : Bool := false
  /-- a: de zwaarste vrijheidsstraf die de officier voor ogen heeft, in dagen. -/
  vrijheidsstraf : Nat := 0
  ingewikkeld : Bool := false
  /-- c: ook meerderjarige verdachten en niet te splitsen. -/
  metMeerderjarigenOnsplitsbaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 495 lid 2 en 3: meervoudige kamer, met de kinderrechter erin. -/
@[artikel "495" 1, artikel "495" 2, artikel "495" 3, artikel "499" 1, artikel "499" 2]
def Jeugdzaak.meervoudig (z : Jeugdzaak) : Bool :=
  z.pij || decide (maand 6 < z.vrijheidsstraf) || z.ingewikkeld || z.metMeerderjarigenOnsplitsbaar

/-- **De kinderrechter gaat tot zes maanden, de politierechter tot een jaar.** -/
theorem art495_lagerDanPolitierechter : ({ vrijheidsstraf := maand 7 } : Jeugdzaak).meervoudig = true ∧ art368_politierechter true (maand 7) = true := by
  decide

/-- Art. 495 lid 4 en 5: feiten van na de achttiende verjaardag kunnen mee als zij gelijktijdig met een jeugdfeit worden vervolgd; de rechter kan dan ook
daarvoor jeugdrecht toepassen. **Lid 6 verwijst voor de voeging naar art. 263 en 287, maar die gaan over getuigen; voeging staat in art. 259 en
285.** -/
@[artikel "495" 4, artikel "495" 5, artikel "495" 6]
def art495_ookLaterFeit (gelijktijdigMetJeugdfeit : Bool) : Bool := gelijktijdigMetJeugdfeit

/-- Wat het gerecht doet als de jeugdige niet komt (art. 495a). -/
@[artikel "495a" 2, artikel "495a" 3]
inductive NietVerschenenJeugdige where
  /-- Uitstel met bevel tot medebrenging. -/
  | medebrenging
  | verstek
  /-- Hij is inmiddels achttien: de gewone regels. -/
  | gewoneRegels
  deriving DecidableEq, Repr

/-- Art. 495a: verschijnen is verplicht zolang hij onder de achttien is; bij een misdrijf volgt medebrenging, behalve zonder bekende verblijfplaats, bij
bijzondere omstandigheden of een formele einduitspraak. -/
@[artikel "495a" 1, artikel "495a" 2, artikel "495a" 3, artikel "495a" 4]
def art495a_gevolg (leeftijdNu : Nat) (misdrijf formeleUitspraak bijzondereReden : Bool) : NietVerschenenJeugdige :=
  if 18 ≤ leeftijdNu then .gewoneRegels
  else if misdrijf && !formeleUitspraak && !bijzondereReden then .medebrenging else .verstek

/-- Art. 495b: gesloten deuren, tenzij openbaarheid zwaarder weegt; het slachtoffer mag erbij, tenzij bijzondere redenen. -/
@[artikel "495b" 1, artikel "495b" 2]
def art495b_gesloten (openbaarheidWeegtZwaarder : Bool) : Bool := !openbaarheidWeegtZwaarder

/-- **Bij volwassenen is openbaarheid de regel en geslotenheid de uitzondering, bij jeugdigen andersom.** -/
theorem art495b_omgekeerd : art495b_gesloten false = true ∧ art269_gesloten none true true = false := by decide

/-- Art. 496 en 496a: ouders of voogd moeten komen; blijven zij weg bij een misdrijf, dan wordt aangehouden, behalve bij een formele uitspraak, zonder
bekende verblijfplaats of als hun aanwezigheid niet in zijn belang is. -/
@[artikel "496" 1, artikel "496a" 1, artikel "496a" 2, artikel "496a" 3]
def art496a_aanhouden (misdrijf formeleUitspraak geenVerblijfplaats nietInBelang : Bool) : Bool :=
  misdrijf && !formeleUitspraak && !geenVerblijfplaats && !nietInBelang

/-- Wie de jeugdige op de zitting vergezelt (art. 496 lid 1–3). -/
@[artikel "496" 2, artikel "496" 3]
def art496_begeleider (oudersOnwenselijkOfOnbereikbaar geschikteVertrouwenspersoon : Bool) : Ingelichte :=
  if !oudersOnwenselijkOfOnbereikbaar then .ouders
  else if geschikteVertrouwenspersoon then .vertrouwenspersoon else .raadVoorDeKinderbescherming

/-- Art. 496 lid 4 en 5, 497 en 498: ouders mogen reageren op verklaringen; buiten hun aanwezigheid horen kan alleen bij gesloten deuren. Vragen over de
persoonlijkheid kunnen buiten de jeugdige om, en de raad kan meer inlichten. -/
@[artikel "496" 4, artikel "496" 5, artikel "497" 1, artikel "497" 2, artikel "498"]
def art496_zonderOuders (bevel openbareZitting : Bool) : Bool := bevel && !openbareZitting

/-- Art. 500 en 501: bij de kantonrechter gelden art. 495b en 496–498, niet de verschijningsplicht van art. 495a; in hoger beroep wel alles. -/
@[artikel "500" 1, artikel "500" 2, artikel "501"]
def art500_verschijningsplicht (kantonrechter hogerBeroep : Bool) : Bool := hogerBeroep || !kantonrechter

/-- Art. 502 lid 1: onder de zestien heeft de raadsman alle bevoegdheden van de verdachte ook zelf. -/
@[artikel "502" 1]
def art502_raadsmanZelfstandig (leeftijd : Nat) : Bool := decide (leeftijd < 16)

/-- Art. 502 lid 2: tegen het rechtsmiddel (of het ontbreken) door de raadsman kan de jeugdige of zijn vertegenwoordiger binnen drie dagen na de termijn
bezwaar maken; gegrond geeft drie nieuwe dagen. -/
@[artikel "502" 2]
def art502_bezwaarTot (eindeTermijn : Dag) : Dag := uitersteDag eindeTermijn 3

/-- Art. 503: stukken gaan ook naar ouders of voogd met een bekende verblijfplaats in Nederland, en naar de raadsman; samenwonende ouders krijgen er
één. -/
@[artikel "503" 1, artikel "503" 2]
def art503_stukkenOuders (minderjarig : Bool) (adressenInNederland : List Nat) : Nat := if minderjarig then adressenInNederland.eraseDups.length else 0

/-! ## Verdachten met een stoornis (art. 509a–509d) -/

/-- Art. 509a: de rechter verklaart dat een meerderjarige zijn belangen door een stoornis niet behoorlijk kan behartigen; ambtshalve, op voordracht,
vordering of verzoek van de genoemden. -/
@[artikel "509a" 1, artikel "509a" 2, artikel "509a" 3]
def art509a_verklaren (leeftijd : Nat) (vermoedStoornis nietInStaat : Bool) : Bool := decide (18 ≤ leeftijd) && vermoedStoornis && nietInStaat

/-- Art. 509b lid 1 en 2: na eventueel onderzoek; geen rechtsmiddel, wel altijd herroepbaar, zonder terugwerkende kracht. -/
@[artikel "509b" 1, artikel "509b" 2]
def art509b_herroepbaar (rechtsmiddel : Bool) : Bool := !rechtsmiddel

/-- Art. 509c en 509d: hij krijgt een raadsman met alle bevoegdheden van de verdachte (op elke leeftijd), en jeugdregels gelden: gesloten deuren,
verschijningsplicht en het beroep op ouders, dan de curator. Verstek kan als niemand zijn komst nodig vindt en de raadsman er is. -/
@[artikel "509c", artikel "509d" 1, artikel "509d" 2, artikel "509d" 3]
def art509d_verstek (komstNodigOfGewenst raadsmanVerschenen raadsmanVerzet : Bool) : Bool :=
  !komstNodigOfGewenst && raadsmanVerschenen && !raadsmanVerzet

end Wetgeving.WetboekVanStrafvordering
