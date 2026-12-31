import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Aanhouding

/-!
# Wetboek van Strafvordering, Boek 1, titel IV, derde afdeling, § 1–3: inbeslagneming (art. 94–114)

Bron: BWBR0001903, toestand van 1 juli 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (Boetecategorie)

/-! ## Art. 94–94d: wat vatbaar is voor beslag -/

/-- Een reden om een voorwerp in beslag te nemen (art. 94 en 94a). -/
@[artikel "94" 1, artikel "94" 2, artikel "94a" 1, artikel "94a" 2, artikel "94a" 3]
inductive Beslaggrond where
  /-- Art. 94 lid 1: waarheidsvinding of aantonen van wederrechtelijk verkregen voordeel. -/
  | waarheid
  /-- Art. 94 lid 2: verbeurdverklaring of onttrekking aan het verkeer is mogelijk. -/
  | verbeurdOfOnttrokken
  /-- Art. 94a lid 1: verhaal van een geldboete. -/
  | verhaalBoete
  /-- Art. 94a lid 2: verhaal van een ontnemingsmaatregel; ook nog na de veroordeling. -/
  | verhaalOntneming
  /-- Art. 94a lid 3: verhaal van een schadevergoedingsmaatregel (art. 36f Sr). -/
  | verhaalSchade
  deriving DecidableEq, Repr

/-- Conservatoir beslag (art. 94a) in plaats van klassiek beslag (art. 94). -/
def Beslaggrond.conservatoir : Beslaggrond → Bool
  | .waarheid | .verbeurdOfOnttrokken => false
  | _ => true

/-- Is op het feit een geldboete van minstens categorie `n` gesteld? -/
def Feit.boeteVan (f : Feit) (n : Nat) : Bool :=
  match f.straf.geldboete with
  | .categorie c => decide (n ≤ c.nummer)
  | _ => false

/-- Art. 94a lid 1–3: de laagste boetecategorie die op het misdrijf moet staan. -/
@[artikel "94a" 1, artikel "94a" 2, artikel "94a" 3]
def Beslaggrond.boetecategorie : Beslaggrond → Option Nat
  | .waarheid | .verbeurdOfOnttrokken => none
  | .verhaalBoete | .verhaalOntneming => some 5
  | .verhaalSchade => some 4

/-- Is beslag op deze grond mogelijk? `voordoet`: het voorwerp dient de waarheid, kan verbeurd worden verklaard enzovoort. -/
@[artikel "94" 1, artikel "94" 2, artikel "94a"]
def Beslaggrond.mogelijk (g : Beslaggrond) (f : Feit) (veroordeeld voordoet : Bool) : Bool :=
  voordoet && match g.boetecategorie with
    | none => true
    | some n => f.soort == .misdrijf && f.boeteVan n && (!veroordeeld || g == .verhaalOntneming)

/-- **Voor het slachtoffer kan eerder beslag worden gelegd dan voor de Staat.** Bij een misdrijf met een boete van hoogstens de vierde
categorie kan alleen voor de schadevergoeding conservatoir beslag worden gelegd, niet voor de boete of de ontneming. -/
theorem art94a_slachtofferVoor (f : Feit) (v : Bool) (h : f.straf.geldboete = .categorie .vierde) :
    Beslaggrond.verhaalBoete.mogelijk f v true = false ∧ Beslaggrond.verhaalOntneming.mogelijk f v true = false ∧
      Beslaggrond.verhaalSchade.mogelijk f false true = (f.soort == .misdrijf) := by
  simp [Beslaggrond.mogelijk, Beslaggrond.boetecategorie, Feit.boeteVan, h, Boetecategorie.nummer]

/-- Art. 94 lid 3: de kennisgeving van inbeslagneming. Altijd door de opsporingsambtenaar, ook als de officier of rechter-commissaris
beslag legt; zo mogelijk een bewijs van ontvangst; de hulpofficier beoordeelt of het beslag blijft. -/
@[artikel "94" 3]
def art94_lid3_afgehandeld (kennisgeving bewijsOntvangst bewijsMogelijk bijHulpofficier : Bool) : Bool :=
  kennisgeving && (bewijsOntvangst || !bewijsMogelijk) && bijHulpofficier

/-- Voorwerpen van een ander (art. 94a lid 4 en 5). Waarden in centen. -/
@[artikel "94a" 4, artikel "94a" 5]
structure Schijnbezit where
  /-- Lid 4: het voorwerp ging naar de ander met het kennelijke doel het verhaal te bemoeilijken. -/
  doelVerijdelen : Bool
  /-- Lid 4: de ander wist dat of kon het redelijkerwijs vermoeden. -/
  wetenschap : Bool
  waardeDoorgeschoven : Nat
  /-- Lid 5: de waarde van andere voorwerpen van die persoon die ook in beslag worden genomen. -/
  waardeAndere : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 94a lid 4 en 5: mag bij die ander beslag worden gelegd? -/
@[artikel "94a" 4, artikel "94a" 5]
def Schijnbezit.beslag (s : Schijnbezit) : Bool := s.doelVerijdelen && s.wetenschap && decide (s.waardeAndere ≤ s.waardeDoorgeschoven)

/-- Bij een derde kan zo tot tweemaal de doorgeschoven waarde worden beslagen, niet meer. -/
theorem art94a_lid5_tweemaal (s : Schijnbezit) (h : s.beslag = true) :
    s.waardeDoorgeschoven + s.waardeAndere ≤ 2 * s.waardeDoorgeschoven := by
  simp only [Schijnbezit.beslag, Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- De soort voorwerp; "voorwerpen" zijn alle zaken en alle vermogensrechten (art. 94a lid 6). -/
@[artikel "94a" 6, artikel "94b"]
inductive Voorwerp where
  | roerendeZaak | geld
  | vordering | rechtToonderOfOrder
  | aandeelOpNaam | onroerendRegistergoed | schipOfLuchtvaartuig
  deriving DecidableEq, Repr

/-- Hoe het beslag wordt gelegd (art. 94b). -/
@[artikel "94b"]
inductive Beslagwijze where
  | feitelijk
  /-- 1°: schriftelijke kennisgeving aan de schuldenaar. -/
  | kennisgevingSchuldenaar
  /-- 2°: beslag op het papier. -/
  | opHetPapier
  /-- 3°: door de gerechtsdeurwaarder, met de formaliteiten van het Wetboek van Burgerlijke Rechtsvordering. -/
  | gerechtsdeurwaarder
  /-- 4°: met de formaliteiten voor betekening en registers. -/
  | formaliteitenRegister
  deriving DecidableEq, Repr

@[artikel "94b"]
def Voorwerp.wijze : Voorwerp → Beslagwijze
  | .roerendeZaak | .geld => .feitelijk
  | .vordering => .kennisgevingSchuldenaar
  | .rechtToonderOfOrder => .opHetPapier
  | .aandeelOpNaam | .onroerendRegistergoed => .gerechtsdeurwaarder
  | .schipOfLuchtvaartuig => .formaliteitenRegister

/-- Een eis van het gewone conservatoire beslag (Derde Boek, vierde titel, Rv), en of die in het strafrecht geldt. -/
@[artikel "94c"]
inductive BeslageisRv where
  /-- a. -/ | verlofVoorzieningenrechter
  /-- a. -/ | vreesVerduistering
  /-- b: het maximumbedrag van het verhaal staat in het proces-verbaal of exploot. -/ | maximumbedrag
  /-- c. -/ | termijnEisHoofdzaak
  /-- e: de betekening binnen de termijn, op straffe van nietigheid; blijft gelden bij art. 94b onder 3°. -/ | termijnBetekening
  /-- f. -/ | art721
  /-- g. -/ | art722
  /-- De overige bepalingen van de titel. -/ | overig
  deriving DecidableEq, Repr

@[artikel "94c"]
def BeslageisRv.geldt (v : Voorwerp) : BeslageisRv → Bool
  | .maximumbedrag | .overig => true
  | .termijnBetekening => v.wijze == .gerechtsdeurwaarder
  | _ => false

/-- Art. 94c onder d: voor gewone roerende zaken en rechten aan toonder of order volstaat een proces-verbaal van een
opsporingsambtenaar met een bewijs van ontvangst. Bij bewaring gelden art. 117 en 118 (onder h), en het beslag eindigt volgens dit
wetboek (onder i). -/
@[artikel "94c"]
def Voorwerp.eenvoudigProcesverbaal (v : Voorwerp) : Bool := v == .roerendeZaak || v == .geld || v == .rechtToonderOfOrder

/-- Art. 94d lid 2: het vermoeden van wetenschap bij een onverplichte rechtshandeling: verricht binnen een jaar vóór het begin van de
vervolging, van datum tot datum. -/
@[artikel "94d" 2]
def art94d_vermoeden (handeling vervolging : Dag) : Bool := decide (handeling ≤ vervolging) && decide (vervolging ≤ Kalender.jarenLater handeling 1)

/-- **Een jaar loopt van datum tot datum, ook over 29 februari heen.** Een schenking van 1 maart 2027 valt bij een vervolging op 1 maart 2028 nog onder het vermoeden, al liggen er
366 dagen tussen; een dag later niet meer. -/
theorem art94d_schrikkeljaar :
    art94d_vermoeden (Datum.nr ⟨2027, 3, 1⟩) (Datum.nr ⟨2028, 3, 1⟩) = true ∧ art94d_vermoeden (Datum.nr ⟨2027, 3, 1⟩) (Datum.nr ⟨2028, 3, 2⟩) = false := by decide +kernel

/-- Art. 94d lid 1, 3 en 4: de officier kan namens de Staat benadelende rechtshandelingen aantasten en in het faillissement opkomen (zo
nodig voor een voorwaardelijke vordering). Faillissement neemt de eerste bevoegdheid alleen weg als de curator de voorwerpen
opvordert. -/
@[artikel "94d" 1, artikel "94d" 3, artikel "94d" 4]
def art94d_aantasten (failliet curatorVordertOp : Bool) : Bool := !(failliet && curatorVordertOp)

/-! ## Art. 95–99a en 104–110: wie mag wat -/

/-- Wie beslag legt of doorzoekt. -/
inductive Beslaglegger where
  | opsporingsambtenaar | hulpofficier | officier | rechterCommissaris
  deriving DecidableEq, Repr

/-- De plaats die wordt doorzocht. -/
inductive Zoekplaats where
  | vervoermiddel
  /-- Het woongedeelte van een vervoermiddel. -/
  | woongedeelteVervoermiddel
  | woning
  /-- Het kantoor van een verschoningsgerechtigde (art. 218 en 218a). -/
  | kantoorGeheimhouder
  | andere
  deriving DecidableEq, Repr

/-- De omstandigheden van een doorzoeking. -/
structure Doorzoeking where
  heterdaad : Bool := false
  feit : Feit
  toestemmingBewoner : Bool := false
  /-- Dringende noodzaak, en de bevoegde hogere functionaris kan niet worden afgewacht. -/
  dringend : Bool := false
  machtigingOfficier : Bool := false
  machtigingRC : Bool := false
  /-- Art. 96c lid 2: spoed of onbereikbaarheid, en de machtiging is binnen drie dagen alsnog verleend. -/
  machtigingAchteraf : Bool := false
  /-- Art. 104, 105 en 110: vordering van de officier, of de rechter-commissaris is al bezig (art. 181–183). -/
  vorderingOfOnderzoek : Bool := false
  deriving DecidableEq, Repr

/-- "Ontdekking op heterdaad van een strafbaar feit of verdenking van een misdrijf als omschreven in artikel 67, eerste lid". -/
def Doorzoeking.geval (d : Doorzoeking) : Bool := d.heterdaad || d.feit.voorlopigeHechtenis

/-- Is binnentreden in een woning nodig zonder dat de bewoner het goedvindt? -/
def Doorzoeking.woningZonderToestemming (d : Doorzoeking) (p : Zoekplaats) : Bool :=
  (p == .woning || p == .woongedeelteVervoermiddel) && !d.toestemmingBewoner

/-- Art. 96b, 96c, 97 en 110: is deze functionaris bevoegd deze plaats te doorzoeken?

Het kantoor van een geheimhouder is voor de officier gesloten (art. 96c lid 1); alleen de rechter-commissaris komt er binnen, binnen
de grenzen van art. 98. -/
@[artikel "96b" 1, artikel "96c" 1, artikel "96c" 2, artikel "97" 1, artikel "97" 2, artikel "97" 3, artikel "110" 1]
def Beslaglegger.magDoorzoeken (d : Doorzoeking) (p : Zoekplaats) : Beslaglegger → Bool
  | .opsporingsambtenaar =>
      d.geval && (p == .vervoermiddel || (p == .woongedeelteVervoermiddel && d.toestemmingBewoner))
  | .hulpofficier =>
      d.geval && (p == .vervoermiddel || (p == .woongedeelteVervoermiddel && d.toestemmingBewoner) ||
        (p != .kantoorGeheimhouder && d.dringend &&
          if d.woningZonderToestemming p then d.machtigingRC else d.machtigingOfficier || d.machtigingAchteraf))
  | .officier =>
      d.geval && p != .kantoorGeheimhouder && (!d.woningZonderToestemming p || (d.dringend && d.machtigingRC))
  | .rechterCommissaris => d.vorderingOfOnderzoek

/-- **Een woning gaat alleen open met een rechter.** Zonder toestemming van de bewoner en zonder machtiging van de rechter-commissaris
kan alleen hijzelf doorzoeken. -/
theorem art97_woningRechter (d : Doorzoeking) (w : Beslaglegger) (t : d.toestemmingBewoner = false) (m : d.machtigingRC = false)
    (h : w.magDoorzoeken d .woning = true) : w = .rechterCommissaris := by
  cases w <;> simp_all [Beslaglegger.magDoorzoeken, Doorzoeking.woningZonderToestemming]

/-- **Voor een woning helpt een machtiging achteraf niet.** De drie dagen van art. 96c lid 2 gelden alleen voor andere plaatsen. -/
theorem art97_nietAchteraf (d : Doorzoeking) (t : d.toestemmingBewoner = false) (m : d.machtigingRC = false) :
    Beslaglegger.hulpofficier.magDoorzoeken d .woning = false := by
  simp [Beslaglegger.magDoorzoeken, Doorzoeking.woningZonderToestemming, t, m]

/-- Op heterdaad van een licht feit mag de officier een kantoor of loods doorzoeken: het geval vraagt dan geen misdrijf. -/
theorem art96c_heterdaadElkFeit (f : Feit) : Beslaglegger.officier.magDoorzoeken { heterdaad := true, feit := f } .andere = true := by
  simp [Beslaglegger.magDoorzoeken, Doorzoeking.geval, Doorzoeking.woningZonderToestemming]

/-- Art. 97 lid 4: de hulpofficier met machtiging van de rechter-commissaris heeft geen aparte machtiging nodig van art. 2 Algemene wet
op het binnentreden. -/
@[artikel "97" 4]
def art97_lid4_binnentreden (machtigingRC : Bool) (b : AlgemeneWetOpHetBinnentreden.Binnentreding) : Bool :=
  machtigingRC || AlgemeneWetOpHetBinnentreden.art2_machtigingInOrde b

/-- Art. 96c lid 2: is de machtiging achteraf op tijd? Weigert de officier haar, dan maakt hij de gevolgen zo veel mogelijk
ongedaan. -/
@[artikel "96c" 2]
def art96c_achterafOpTijd (doorzoeking machtiging : Dag) : Bool := tijdig doorzoeking 3 machtiging

/-- Art. 96c lid 3 en 110 lid 2: wie de leiding heeft en wie erbij moet zijn. Bij de rechter-commissaris is de officier aanwezig, of bij
diens verhindering een hulpofficier. -/
@[artikel "96c" 3, artikel "110" 2]
def Beslaglegger.aanwezig : Beslaglegger → List Beslaglegger
  | .rechterCommissaris => [.rechterCommissaris, .officier]
  | w => [w]

/-- Art. 95, 96 lid 1 en 104 lid 1: bevoegdheid om zonder doorzoeking beslag te leggen. De opsporingsambtenaar mag dat bij wie hij staande
houdt of aanhoudt (`meegevoerd`), en in de gevallen van art. 96, waarvoor hij elke plaats mag betreden. Voor onderzoek aan kleding
en lichaam geldt art. 56 (art. 95 lid 2). -/
@[artikel "95" 1, artikel "95" 2, artikel "96" 1, artikel "104" 1]
def Beslaglegger.magBeslagLeggen (d : Doorzoeking) (meegevoerd vatbaar : Bool) : Beslaglegger → Bool
  | .rechterCommissaris => vatbaar && d.vorderingOfOnderzoek
  | _ => vatbaar && (meegevoerd || d.geval)

/-- Betreden is geen doorzoeken: de opsporingsambtenaar mag bij een misdrijf van art. 67 elke plaats betreden, maar alleen een
vervoermiddel doorzoeken. -/
theorem art96_betredenNietDoorzoeken (d : Doorzoeking) (h : d.geval = true) :
    Beslaglegger.opsporingsambtenaar.magBeslagLeggen d false true = true ∧
      Beslaglegger.opsporingsambtenaar.magDoorzoeken d .andere = false := by
  simp [Beslaglegger.magBeslagLeggen, Beslaglegger.magDoorzoeken, h]

/-- Art. 96 lid 2, 96c lid 4 en 97 lid 5: bevriezen in afwachting van de doorzoeking, ook door de vrijheid van aanwezigen te beperken. -/
@[artikel "96" 2, artikel "96c" 4, artikel "97" 5]
def art96_bevriezen (inAfwachtingBevoegde redelijkerwijsNodig : Bool) : Bool := inAfwachtingBevoegde && redelijkerwijsNodig

/-- Art. 96b lid 2: de opsporingsambtenaar laat het vervoermiddel stoppen en overbrengen, als dat voor de doorzoeking nodig is. -/
@[artikel "96b" 2]
def art96b_stoppen (d : Doorzoeking) (noodzakelijk : Bool) : Bool := d.geval && noodzakelijk

/-! ## Verschoning en uitlevering -/

/-- Een persoon die zich kan verschonen (art. 217–219), zoals art. 96a lid 3 hem kent. -/
@[artikel "96a" 3]
inductive Verschoner where
  /-- a: bloed- of aanverwant, (vroegere) echtgenoot of partner (art. 217). -/
  | verwant
  /-- b: geheimhouder of journalist (art. 218 en 218a), voor zover voldoen met zijn plicht tot geheimhouding strijdt. -/
  | geheimhouder (strijdig : Bool)
  /-- c: wie zichzelf of een verwant aan vervolging zou blootstellen (art. 219). -/
  | gevaarVervolging (gevaar : Bool)
  | geen
  deriving DecidableEq, Repr

/-- Art. 96a lid 3: is deze persoon niet verplicht te voldoen? Veel latere bepalingen verklaren dit lid van toepassing. -/
@[artikel "96a" 3]
def Verschoner.vrijgesteld : Verschoner → Bool
  | .verwant => true
  | .geheimhouder strijdig => strijdig
  | .gevaarVervolging gevaar => gevaar
  | .geen => false

/-- Een brief, pakket of ander bericht (art. 96a lid 4, 100 en 114). -/
@[artikel "96a" 4, artikel "100" 1]
structure Poststuk where
  /-- Van de verdachte afkomstig, voor hem bestemd of op hem betrekking hebbend. -/
  betreftVerdachte : Bool
  /-- Het voorwerp van het feit, of tot het begaan daarvan gediend. -/
  voorwerpOfMiddel : Bool
  gesloten : Bool := true
  /-- Toevertrouwd aan een post- of vervoerbedrijf of telecomaanbieder. -/
  bijVervoerder : Bool := false
  deriving DecidableEq, Repr

def Poststuk.relevant (p : Poststuk) : Bool := p.betreftVerdachte || p.voorwerpOfMiddel

/-- Art. 96a en 105: bevel tot uitlevering. Van de opsporingsambtenaar bij een misdrijf van art. 67, van de rechter-commissaris op
vordering of tijdens zijn onderzoek. Nooit aan de verdachte. -/
@[artikel "96a" 1, artikel "96a" 2, artikel "96a" 4, artikel "96a" 5, artikel "105" 1, artikel "105" 2, artikel "105" 3]
def art96a_uitlevering (d : Doorzoeking) (doorRC vermoedelijkHouder verdachte : Bool) (brief : Option Poststuk) : Bool :=
  (if doorRC then d.vorderingOfOnderzoek else d.feit.voorlopigeHechtenis && brief.all (!·.bijVervoerder)) &&
    vermoedelijkHouder && !verdachte && brief.all (·.relevant)

/-- De houder moet voldoen als het bevel mag en hij zich niet kan verschonen. -/
@[artikel "96a"]
def art96a_verplicht (bevelMag : Bool) (v : Verschoner) : Bool := bevelMag && !v.vrijgesteld

/-- **De verdachte hoeft nooit zelf bewijsstukken uit te leveren**, ook niet aan de rechter-commissaris. -/
theorem art96a_nietVerdachte (d : Doorzoeking) (rc h : Bool) (b : Option Poststuk) : art96a_uitlevering d rc h true b = false := by
  simp [art96a_uitlevering]

/-- **Uitleveren moet alleen een ander dan de verdachte, en alleen wie zich niet kan verschonen.** Een verwant van de verdachte krijgt
het bevel wel, maar hoeft er niet aan te voldoen. -/
theorem art96a_alleenDerden (d : Doorzoeking) (rc h verdachte : Bool) (b : Option Poststuk) (v : Verschoner)
    (hv : art96a_verplicht (art96a_uitlevering d rc h verdachte b) v = true) : verdachte = false ∧ v ≠ .verwant := by
  cases verdachte
  · refine ⟨rfl, ?_⟩
    rintro rfl
    simp [art96a_verplicht, Verschoner.vrijgesteld] at hv
  · simp [art96a_verplicht, art96a_nietVerdachte] at hv

/-- Art. 98 lid 1 en 5, en 104 lid 2: brieven bij een geheimhouder. Alleen met zijn toestemming of als zijn geheimhouding zich er niet
toe uitstrekt; bij een doorzoeking ook brieven die het voorwerp of het middel van het feit zijn. -/
@[artikel "98" 1, artikel "98" 5, artikel "104" 2, artikel "110" 3]
def art98_brief (toestemming geheimhoudingStrektZichUit : Bool) (p : Poststuk) : Bool :=
  toestemming || !geheimhoudingStrektZichUit || p.voorwerpOfMiddel

/-- Bezwaar van een geheimhouder (art. 98 lid 2–4). -/
@[artikel "98" 2, artikel "98" 3, artikel "98" 4]
structure Geheimhoudersbezwaar where
  bezwaar : Bool
  /-- Lid 2: de rechter-commissaris staat de inbeslagneming toe. -/
  rcStaatToe : Bool := false
  /-- Lid 4: de betekening van die beschikking. -/
  betekend : Dag := 0
  klaagschrift : Option Dag := none
  /-- Lid 3: het beklag is onherroepelijk ongegrond verklaard. -/
  beklagOngegrond : Bool := false
  deriving DecidableEq, Repr

/-- Art. 98 lid 2–4: mag op deze dag kennis worden genomen van de stukken? Zonder bezwaar wel; anders pas na de beslissing van de
rechter-commissaris en als de veertien dagen voor beklag voorbij zijn, of het beklag onherroepelijk is afgewezen. Hij kan zich laten
voorlichten door de beroepsgroep (lid 6). -/
@[artikel "98" 2, artikel "98" 3, artikel "98" 4, artikel "98" 6]
def Geheimhoudersbezwaar.magLezen (b : Geheimhoudersbezwaar) (op : Dag) : Bool :=
  !b.bezwaar || (b.rcStaatToe &&
    if b.klaagschrift.any (tijdig b.betekend 14) then b.beklagOngegrond else decide (uitersteDag b.betekend 14 < op))

/-- Een bezwaar houdt het lezen altijd tegen tot de rechter-commissaris heeft beslist. -/
theorem art98_eerstRechter (b : Geheimhoudersbezwaar) (op : Dag) (h : b.bezwaar = true) (r : b.rcStaatToe = false) :
    b.magLezen op = false := by simp [Geheimhoudersbezwaar.magLezen, h, r]

/-- Art. 99: beslag in een woning: eerst horen en vragen om vrijwillige afgifte, en daarna gelegenheid tot een verklaring; beide
alleen als het onderzoek dat toelaat.

Het eerste lid zegt "tenzij het belang van het onderzoek dit vordert". Letterlijk vordert dat belang dan het horen zelf; bedoeld is dat
het horen vervalt als het belang van het onderzoek dat vordert. -/
@[artikel "99" 1, artikel "99" 2]
def art99_inOrde (vergeefsUitgenodigd belangVerzetZich gelegenheidVerklaring : Bool) : Bool :=
  belangVerzetZich || (vergeefsUitgenodigd && gelegenheidVerklaring)

/-- Art. 99a: de raadsman mag erbij zijn, maar de doorzoeking wacht niet op hem. -/
@[artikel "99a"]
def art99a_wachten (_raadsmanOnderweg : Bool) : Bool := false

/-! ## Art. 100–102a en 114: post -/

/-- Art. 100: kan de officier de uitlevering van post bevelen? Alleen post die klaarblijkelijk met de verdachte of het feit te maken
heeft. De vervoerder geeft op vordering inlichtingen, met de verschoningsrechten van art. 217–219 (lid 2). De rechter-commissaris heeft
tijdens zijn onderzoek dezelfde bevoegdheid (art. 114 lid 1). -/
@[artikel "100" 1, artikel "100" 2, artikel "114" 1]
def art100_uitlevering (d : Doorzoeking) (p : Poststuk) (doorRC : Bool) : Bool :=
  p.bijVervoerder && p.relevant && (d.geval || (doorRC && d.vorderingOfOnderzoek))

/-- Art. 101 lid 2 en 3, 102a en 114 lid 2: mag de inhoud van dit poststuk worden gelezen? Een gesloten stuk alleen na (mondelinge of
schriftelijke) machtiging van de rechter-commissaris, of als hij het zelf bepaalt. -/
@[artikel "101" 2, artikel "101" 3, artikel "102a" 1, artikel "102a" 3, artikel "114" 2]
def Poststuk.magOpenen (p : Poststuk) (machtigingRC : Bool) : Bool := !p.gesloten || (machtigingRC && p.relevant)

/-- **Het briefgeheim vraagt een rechter.** Dit is de wettelijke uitwerking van art. 13 van de Grondwet. -/
theorem art101_rechter (p : Poststuk) (h : p.gesloten = true) : p.magOpenen false = false := by simp [Poststuk.magOpenen, h]

/-- Waar een in beslag genomen poststuk heen gaat (art. 101, 102 en 102a). -/
@[artikel "101" 1, artikel "101" 4, artikel "102" 1, artikel "102a" 2]
inductive Bestemming where
  | processtukken
  /-- Terug naar de vervoerder, ter verzending. -/
  | vervoerder
  /-- Na opening gesloten en doorgezonden aan de geadresseerde. -/
  | geadresseerde
  /-- Art. 102a: terug naar degene bij wie de brief in beslag is genomen. -/
  | beslagene
  deriving DecidableEq, Repr

/-- Art. 101 lid 1 en 4, 102 lid 1 en 102a lid 2–3: de bestemming. -/
@[artikel "101" 1, artikel "101" 4, artikel "102" 1, artikel "102a" 2, artikel "102a" 3]
def Poststuk.bestemming (p : Poststuk) (gehandhaafd geopend vanBelang : Bool) : Bestemming :=
  if gehandhaafd && geopend && vanBelang then .processtukken
  else if !p.bijVervoerder then .beslagene
  else if gehandhaafd && geopend then .geadresseerde
  else .vervoerder

/-- Art. 102 lid 2–4: waarmerken als het onderzoek dat toelaat, geheimhouding van wat niet in het dossier komt, en een proces-verbaal
van beslag, teruggave, opening en verzending. -/
@[artikel "102" 2, artikel "102" 3, artikel "102" 4]
def art102_geheim (bijProcesstukken : Bool) : Bool := !bijProcesstukken

/-! ## Art. 103: machtiging voor conservatoir beslag -/

/-- De machtiging van de rechter-commissaris (art. 103). -/
@[artikel "103"]
inductive Beslagmachtiging where
  | geen | mondeling | schriftelijk
  deriving DecidableEq, Repr

/-- Art. 103 lid 1, 3 en 4: is er een geldige machtiging voor beslag op deze grond? Mondeling alleen op heterdaad en niet voor de
voorwerpen van art. 94b. Bij een strafrechtelijk financieel onderzoek volstaat voor ontneming de last van de officier (art. 126b
lid 1). -/
@[artikel "103" 1, artikel "103" 3, artikel "103" 4]
def Beslagmachtiging.volstaat (m : Beslagmachtiging) (g : Beslaggrond) (v : Voorwerp) (heterdaad : Bool)
    (tijdensSFO : Bool := false) : Bool :=
  !g.conservatoir || (tijdensSFO && g == .verhaalOntneming) || match m with
    | .geen => false
    | .mondeling => heterdaad && v.wijze == .feitelijk
    | .schriftelijk => true

/-- Art. 103 lid 2 en 5: betekening aan de verdachte of veroordeelde en aan de derde onder wie beslag ligt; aandelen op naam en
onroerende registergoederen lopen via de gerechtsdeurwaarder. -/
@[artikel "103" 2, artikel "103" 5]
def art103_betekenen (onderDerde : Bool) : List String := "verdachte of veroordeelde" :: if onderDerde then ["derde"] else []

/-! ## Art. 108 en 109 -/

/-- Art. 108: een kosteloos gewaarmerkt afschrift voor de belanghebbende; van een authentiek stuk treedt het in de plaats van het origineel
zolang dat weg is. -/
@[artikel "108" 1, artikel "108" 2]
def art108_vervangtOrigineel (authentiek openbareBewaarder terugOntvangen : Bool) : Bool :=
  authentiek && openbareBewaarder && !terugOntvangen

/-- Art. 109: een stuk dat vastzit in een register: het hele register kan voor bepaalde tijd worden overgebracht. -/
@[artikel "109"]
def art109_registerOverbrengen (afscheidbaar : Bool) : Bool := !afscheidbaar

end Wetgeving.WetboekVanStrafvordering
