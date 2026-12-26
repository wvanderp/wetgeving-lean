import Basis.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnrechtmatigeDaad
import Wetgeving.Rijk.Opiumwet.H01.Middelen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.BijkomendeStraffen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.VoorlopigeHechtenis
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Slachtoffer
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek3.Beschikkingen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Geldsancties
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.TbsEnIsd
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Kamers

/-!
# Wetboek van Strafrecht, Boek 1, titel IIA: maatregelen (art. 36b–38z)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

Duur in dagen (`maand`, `jaar`), tenzij anders vermeld. Of de veiligheid een maatregel eist, is een oordeel en dus invoer.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 36b–36d: onttrekking aan het verkeer -/

/-- Art. 36b lid 1: bij welke beslissing onttrekking kan worden opgelegd. -/
@[artikel "36b" 1]
inductive OnttrekkingBij where
  /-- 1° -/ | veroordeling
  /-- 2°: geen straf op grond van art. 9a. -/ | geenStraf
  /-- 3°: vrijspraak of ontslag van alle rechtsvervolging; `feitVastgesteld`: de rechter stelt vast dat een strafbaar feit is
  begaan. -/ | vrijspraakOfOntslag (feitVastgesteld : Bool)
  /-- 4°: afzonderlijke beschikking. -/ | afzonderlijk (vorderingOM : Bool)
  /-- 5° -/ | strafbeschikking
  deriving DecidableEq, Repr

/-- Art. 36b lid 1: is er een beslissing waarbij de maatregel past? Lid 3: straffen en andere maatregelen ernaast mogen. -/
@[artikel "36b" 1, artikel "36b" 3]
def OnttrekkingBij.mogelijk : OnttrekkingBij → Bool
  | .vrijspraakOfOntslag v => v
  | .afzonderlijk om => om
  | _ => true

/-- Een in beslag genomen voorwerp. -/
structure InBeslagGenomen where
  /-- Het ongecontroleerde bezit is in strijd met de wet of het algemeen belang. -/
  bezitOngewenst : Bool
  /-- Art. 36c: de band met het feit; `none` als die er niet is. -/
  band : Option Voorwerpband := none
  /-- Art. 36d: aangetroffen bij het onderzoek, van de dader of verdachte, en bruikbaar voor soortgelijke feiten. -/
  aangetroffenBijOnderzoek : Bool := false
  vanDaderOfVerdachte : Bool := false
  bruikbaarVoorSoortgelijkFeit : Bool := false
  deriving DecidableEq, Repr

/-- Art. 36c en 36d: is het voorwerp vatbaar voor onttrekking? Art. 36c vraagt een band met het feit, van wie het ook is.
Art. 36d vraagt die niet, maar wel dat het van de dader of verdachte is. -/
@[artikel "36c", artikel "36d"]
def InBeslagGenomen.vatbaar (v : InBeslagGenomen) : Bool :=
  v.bezitOngewenst && (v.band.isSome ||
    (v.aangetroffenBijOnderzoek && v.vanDaderOfVerdachte && v.bruikbaarVoorSoortgelijkFeit))

/-- Art. 36b–36d samen. Lid 2 verklaart art. 33b en 33c van toepassing: de verpakking gaat mee, en wie onevenredig wordt
getroffen krijgt een tegemoetkoming (`art33c_vergoeding`). -/
@[artikel "36b" 1, artikel "36b" 2]
def onttrekkingMogelijk (bij : OnttrekkingBij) (v : InBeslagGenomen) : Bool := bij.mogelijk && v.vatbaar

/-- **Onttrekking kan waar verbeurdverklaring niet kan.** Een wapen van een derde die van niets wist, blijft buiten
verbeurdverklaring maar kan wel worden onttrokken, ook na vrijspraak. -/
theorem onttrekking_ruimer :
    art33a_vatbaar true .hulpmiddel (.ander false false) = false ∧
    onttrekkingMogelijk (.vrijspraakOfOntslag true) { bezitOngewenst := true, band := some .hulpmiddel } = true := by
  decide

/-! ## Art. 36e: ontneming van wederrechtelijk verkregen voordeel -/

/-- De grond voor ontneming. -/
inductive Ontnemingsgrond where
  /-- Lid 2: voordeel uit het feit zelf, of uit andere feiten waarvoor `voldoendeAanwijzingen` bestaan. -/
  | uitFeiten (uitBewezenFeit voldoendeAanwijzingen : Bool)
  /-- Lid 3: aannemelijk is dat het misdrijf of andere strafbare feiten voordeel opleverden. -/
  | aannemelijk (aannemelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 36e lid 1–3: kan ontneming worden opgelegd? Lid 3 vraagt een misdrijf dat met een boete van de vijfde categorie
wordt bedreigd. Interpretatiekeuze: ook de zesde categorie telt. Letterlijk noemt het lid alleen de vijfde. -/
@[artikel "36e" 1, artikel "36e" 2, artikel "36e" 3]
def art36e_mogelijk (veroordeeld vorderingOM : Bool) (soort : Feitsoort) (straf : Strafbedreiging) :
    Ontnemingsgrond → Bool
  | .uitFeiten f a => veroordeeld && vorderingOM && (f || a)
  | .aannemelijk a => veroordeeld && vorderingOM && a && soort == .misdrijf &&
      (straf.geldboete == .categorie .vijfde || straf.geldboete == .categorie .zesde)

/-- Een uitgave of verkregen voorwerp dat het vermoeden van lid 3 kan raken. -/
structure Vermogenspost where
  euro : Nat
  /-- Hoeveel dagen voor het misdrijf. -/
  dagenVoorMisdrijf : Nat
  legaleBronAannemelijk : Bool
  deriving DecidableEq, Repr

/-- Art. 36e lid 3 onder a en b en lid 4: het vermoeden: uitgaven en voorwerpen uit de zes jaar voor het misdrijf zijn
voordeel, tenzij een legale bron aannemelijk is. De rechter kan een kortere periode kiezen, geen langere. -/
@[artikel "36e" 3, artikel "36e" 4]
def art36e_lid3_vermoed (posten : List Vermogenspost) (korterePeriode : Option Nat := none) : Nat :=
  let periode := min (jaar 6) (korterePeriode.getD (jaar 6))
  ((posten.filter fun p => decide (p.dagenVoorMisdrijf ≤ periode) && !p.legaleBronAannemelijk).map (·.euro)).sum

/-- De gegevens waarmee de rechter het te betalen bedrag vaststelt (lid 5–10). -/
structure Ontnemingsbedrag where
  /-- Lid 5: het geschatte voordeel, met bespaarde kosten erbij. -/
  opbrengst : Nat
  bespaardeKosten : Nat := 0
  /-- Lid 8: aftrekbare kosten die rechtstreeks met de feiten samenhangen; aftrek is een bevoegdheid. -/
  kosten : Nat := 0
  /-- Lid 9: betaalde vorderingen van benadeelden en betaalde schadevergoeding op grond van art. 36f. -/
  betaaldAanBenadeelden : Nat := 0
  /-- Lid 10: eerder opgelegde ontneming. -/
  eerderOpgelegd : Nat := 0
  /-- Lid 5: vermindering omdat de draagkracht nu en later tekortschiet, of om een andere reden. -/
  matiging : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 36e lid 5: het geschatte voordeel. -/
@[artikel "36e" 5]
def Ontnemingsbedrag.voordeel (o : Ontnemingsbedrag) : Nat := o.opbrengst + o.bespaardeKosten

/-- Art. 36e lid 5, 8, 9 en 10: het te betalen bedrag. Met eerdere beslissingen moet "rekening worden gehouden"; hier is
dat aftrek. -/
@[artikel "36e" 5, artikel "36e" 8, artikel "36e" 9, artikel "36e" 10]
def Ontnemingsbedrag.teBetalen (o : Ontnemingsbedrag) : Nat :=
  o.voordeel - o.kosten - o.betaaldAanBenadeelden - o.eerderOpgelegd - o.matiging

/-- Art. 36e lid 5, vijfde en zesde zin: kan de rechter letten op de draagkracht? Als die nu en later niet toereikend zal
zijn, op gemotiveerd verzoek, of zonder verzoek ambtshalve of op vordering van de officier van justitie. -/
@[artikel "36e" 5]
def art36e_lid5_draagkracht (verzoekGemotiveerd ambtshalveOfOpVordering nuEnLaterOntoereikend : Bool) : Bool :=
  nuEnLaterOntoereikend && (verzoekGemotiveerd || ambtshalveOfOpVordering)

/-- Ontneming is geen straf: er is nooit meer te betalen dan het voordeel. -/
theorem Ontnemingsbedrag.nietMeerDanVoordeel (o : Ontnemingsbedrag) : o.teBetalen ≤ o.voordeel := by
  simp only [Ontnemingsbedrag.teBetalen]
  omega

/-- Art. 36e lid 7: kan de rechter meer daders samen aansprakelijk stellen, hoofdelijk of voor een deel? Bij lid 3 moet ook aannemelijk zijn dat
zij een economische eenheid vormden die van het voordeel genoot. -/
@[artikel "36e" 7]
def art36e_lid7_samenAansprakelijk (grond : Ontnemingsgrond) (daders : Nat) (economischeEenheid : Bool) : Bool :=
  decide (2 ≤ daders) && match grond with
    | .uitFeiten .. => true
    | .aannemelijk _ => economischeEenheid

/-- Art. 36e lid 7: wat de staat van een dader kan vorderen: het geheel bij hoofdelijkheid, of een bepaald deel. Kan samen aansprakelijk
stellen niet, dan alleen het eigen voordeel. -/
@[artikel "36e" 7]
def art36e_lid7_vordering (samen : Bool) (totaal bepaaldDeel eigenVoordeel : Nat) (hoofdelijk : Bool) : Nat :=
  if !samen then min eigenVoordeel totaal else if hoofdelijk then totaal else min bepaaldDeel totaal

/-- **De partner die zelf niets verdiende, kan toch voor het hele criminele vermogen opdraaien.** Bij het vermoeden van lid 3 kan dat sinds
1 januari 2026, maar alleen als het paar een economische eenheid vormde. -/
theorem art36e_lid7_economischeEenheid (totaal : Nat) (eenheid : Bool) :
    art36e_lid7_vordering (art36e_lid7_samenAansprakelijk (.aannemelijk true) 2 eenheid) totaal 0 0 true = if eenheid then totaal else 0 := by
  cases eenheid <;> simp [art36e_lid7_vordering, art36e_lid7_samenAansprakelijk]

/-- Een dag gijzeling per volle € 25, met een maximum in dagen (art. 36e lid 11 en 36f lid 5). Art. 6:6:25 Wetboek van Strafvordering rekent
net zo. -/
def gijzelingMaximum (bedrag maximum : Nat) : Nat := WetboekVanStrafvordering.gijzelingPerBedrag bedrag maximum

/-- Art. 36e lid 11: gijzeling bij ontneming, hoogstens drie jaar. -/
@[artikel "36e" 11]
def art36e_lid11_gijzeling (bedrag : Nat) : Nat := gijzelingMaximum bedrag (jaar 3)

/-! ## Art. 36f: schadevergoedingsmaatregel -/

/-- Art. 36f lid 1: bij welke beslissing de maatregel kan. -/
@[artikel "36f" 1]
inductive SchadevergoedingBij where
  | veroordelingTotStraf
  | andereMaatregel
  /-- Een zorgmachtiging of rechterlijke machtiging volgens art. 2.3 Wet forensische zorg, met het onderdeel van lid 1 van dat artikel waarop zij
  is gegrond. -/
  | machtigingForensischeZorg (onderdeel : Nat)
  /-- Het feit is erkend, stond in de dagvaarding en telde mee bij de straf ("ad informandum"). -/
  | erkendFeitMeegewogen
  | strafbeschikking
  /-- Een andere uitkomst, zoals vrijspraak. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 36f lid 1: opent deze beslissing de weg naar de maatregel? Van de machtigingen alleen die op grond van onderdeel 1°, 2° of 4°. -/
@[artikel "36f" 1]
def SchadevergoedingBij.opent : SchadevergoedingBij → Bool
  | .anders => false
  | .machtigingForensischeZorg n => n == 1 || n == 2 || n == 4
  | _ => true

/-- Art. 36f lid 1–4: het bedrag dat kan worden opgelegd: hoogstens de schade waarvoor de verdachte naar burgerlijk recht
aansprakelijk is (art. 6:162 BW, met de toerekening van lid 3). Betaling in gedeelten kan volgens art. 24a. Het geld is voor het slachtoffer of voor wie zich volgens art. 51f lid 2 Wetboek
van Strafvordering kan voegen (`voor`). -/
@[artikel "36f" 1, artikel "36f" 2, artikel "36f" 3, artikel "36f" 4]
def art36f_maximum (bij : SchadevergoedingBij) (voor : WetboekVanStrafvordering.Voeger) (gevolg : WetboekVanStrafvordering.Gevolg)
    (feit : BurgerlijkWetboek.Gedraging) (schuld voorZijnRekening : Bool) (schade : Nat) : Nat :=
  if !bij.opent || !voor.kanZichVoegen gevolg ||
      !BurgerlijkWetboek.art6_162_lid1_schadevergoeding feit
        (BurgerlijkWetboek.art6_162_lid3_toerekenbaar schuld voorZijnRekening) (decide (0 < schade)) then 0
  else schade

/-- **Wie uit noodweer handelde, betaalt ook geen schadevergoedingsmaatregel.** Een rechtvaardigingsgrond neemt de onrechtmatigheid
van art. 6:162 lid 2 BW weg, en daarmee de aansprakelijkheid waar art. 36f lid 2 op steunt. -/
theorem art36f_gerechtvaardigd (bij : SchadevergoedingBij) (voor : WetboekVanStrafvordering.Voeger)
    (gevolg : WetboekVanStrafvordering.Gevolg) (feit : BurgerlijkWetboek.Gedraging) (s r : Bool) (schade : Nat)
    (h : feit.rechtvaardigingsgrond = true) : art36f_maximum bij voor gevolg feit s r schade = 0 := by
  simp [art36f_maximum, BurgerlijkWetboek.art6_162_lid1_schadevergoeding, BurgerlijkWetboek.art6_162_lid2_onrechtmatig, h]

/-- **Zonder schuld kan de maatregel toch.** Komt de daad volgens de wet voor rekening van de dader (art. 6:162 lid 3 BW), dan is de
hele schade het maximum, ook als hem geen verwijt treft. Bij tbs is dat van belang: ook een maatregel opent art. 36f. -/
theorem art36f_zonderSchuld (bij : SchadevergoedingBij) (voor : WetboekVanStrafvordering.Voeger)
    (gevolg : WetboekVanStrafvordering.Gevolg) (schade : Nat) (hb : bij.opent = true) (hv : voor.kanZichVoegen gevolg = true) :
    art36f_maximum bij voor gevolg { inbreukOpRecht := true } false true schade = schade ∧
    art36f_maximum bij voor gevolg { inbreukOpRecht := true } false false schade = 0 := by
  cases schade <;>
    simp [art36f_maximum, hb, hv, BurgerlijkWetboek.art6_162_lid1_schadevergoeding, BurgerlijkWetboek.art6_162_lid2_onrechtmatig,
      BurgerlijkWetboek.art6_162_lid3_toerekenbaar]

/-- Art. 36f lid 5: gijzeling bij de schadevergoedingsmaatregel. De rechter bepaalt de duur, hoogstens een jaar. Zij wordt toegepast volgens
art. 6:4:20 Wetboek van Strafvordering: niet bij wie aannemelijk maakt dat hij niet kan betalen. -/
@[artikel "36f" 5]
def art36f_lid5_gijzeling (bedrag : Nat) (kanNietBetalen : Bool := false) : Nat :=
  (WetboekVanStrafvordering.Gijzelingsgrond.schadevergoeding (gijzelingMaximum bedrag (jaar 1))).duur bedrag kanNietBetalen

/-- **Niet betalen aan de staat weegt zwaarder dan niet betalen aan het slachtoffer.** Bij hetzelfde bedrag is de gijzeling
bij ontneming nooit korter; bij € 27.000 is zij drie keer zo lang. -/
theorem gijzeling_verschil (b : Nat) :
    art36f_lid5_gijzeling b ≤ art36e_lid11_gijzeling b ∧
    art36e_lid11_gijzeling 27000 = 3 * art36f_lid5_gijzeling 27000 := by
  constructor
  · have h1 : jaar 1 = 360 := by decide
    have h3 : jaar 3 = 1080 := by decide
    simp only [art36f_lid5_gijzeling, art36e_lid11_gijzeling, gijzelingMaximum, WetboekVanStrafvordering.gijzelingPerBedrag,
      WetboekVanStrafvordering.Gijzelingsgrond.duur, WetboekVanStrafvordering.Gijzelingsgrond.maximum, h1, h3]
    simp only [Bool.false_eq_true, ite_false]
    omega
  · decide

/-! ## Art. 37a–38j: terbeschikkingstelling -/

/-- Een feit uit een andere wet, voor de aanwijzing in art. 37a lid 1 onder 2° en 77s lid 1 onder a. -/
@[artikel "37a" 1, artikel "77s" 1]
inductive FeitElders where
  /-- Art. 175 Wegenverkeerswet 1994: een ongeval met lichamelijk letsel of de dood. `roekeloos`: lid 2. `verhoogd`: lid 3, onder
  invloed of na het niet nakomen van een bevel. -/
  | verkeersongeval (letsel dood roekeloos verhoogd : Bool)
  | opiumwet (bepaling : Opiumwet.Strafbepaling)
  deriving DecidableEq, Repr

/-- Art. 37a lid 1 onder 2° en 77s lid 1 onder a: aangewezen zijn "175, tweede lid, onderdeel b, of derde lid in verbinding met het
eerste lid, onderdeel b, van de Wegenverkeerswet 1994, en 11, tweede lid, van de Opiumwet". -/
@[artikel "37a" 1, artikel "77s" 1]
def FeitElders.aangewezen : FeitElders → Bool
  | .verkeersongeval letsel _ roekeloos verhoogd => letsel && (roekeloos || verhoogd)
  | .opiumwet b => b == .art11 2

vereist Wegenverkeerswet1994 art "175" voor FeitElders.aangewezen omdat "lid 1 onder 2°: ernstige verkeersmisdrijven"

/-- **Een plantage maakt tbs mogelijk, dertig gram hennep niet.** Art. 11 lid 6 Opiumwet haalt de kleine hoeveelheid uit lid 2, en
daarmee ook uit de lijst van art. 37a. Uitvoer (lid 4) en beroepsmatige teelt (lid 3) staan niet op de lijst; daar is de straf van
vier jaar of meer zelf genoeg. -/
theorem FeitElders.hennep (kwekerij : Opiumwet.Schuld) (h : kwekerij = { opzet := true }) :
    (FeitElders.opiumwet (Opiumwet.art11_bepaling .telen true kwekerij)).aangewezen = true ∧
    (FeitElders.opiumwet (Opiumwet.art11_bepaling .aanwezigHebben true { kwekerij with hennepTot30Gram := true })).aangewezen = false ∧
    (FeitElders.opiumwet (Opiumwet.art11_bepaling .inOfUitvoer true kwekerij)).aangewezen = false ∧
    (FeitElders.opiumwet (Opiumwet.art11_bepaling .telen true { kwekerij with beroepOfBedrijf := true })).aangewezen = false := by
  subst h; decide

/-- Zonder opzet valt geen enkele handeling met softdrugs onder de aanwijzing: dan geldt art. 11 lid 1 Opiumwet, een overtreding. -/
theorem FeitElders.softdrugsZonderOpzet (d : Opiumwet.Handeling) (hennep : Bool) (s : Opiumwet.Schuld) (h : s.opzet = false) :
    (FeitElders.opiumwet (Opiumwet.art11_bepaling d hennep s)).aangewezen = false ∧
      Opiumwet.art13_misdrijf (Opiumwet.art11_bepaling d hennep s) = false := by
  simp [Opiumwet.art11_bepaling, h, FeitElders.aangewezen, Opiumwet.art13_misdrijf]

/-- Een verdachte voor wie terbeschikkingstelling wordt overwogen. -/
@[artikel "37a" 1]
structure TbsZaak where
  artikel : Artikelnr
  lid : Nat := 1
  straf : Strafbedreiging
  /-- Het feit staat in een andere wet; dan zegt `artikel` niets. -/
  elders : Option FeitElders := none
  /-- Lid 1 onder 1°: gebrekkige ontwikkeling of ziekelijke stoornis tijdens het feit. -/
  stoornisTijdensFeit : Bool
  /-- De veiligheid van anderen, of de algemene veiligheid van personen of goederen, eist het. -/
  veiligheidEist : Bool
  deriving DecidableEq, Repr

/-- De misdrijven die art. 37a lid 1 onder 2° en 77s lid 1 onder a noemen naast die van vier jaar of meer. Van art. 285 telt
alleen lid 1. -/
@[artikel "37a" 1, artikel "77s" 1]
def aangewezenLichterFeit (artikel : Artikelnr) (lid : Nat) : Bool :=
  srs!"132, 285b, 395".bevat artikel || (artikel == sr!"285" && lid == 1)

/-- Art. 37a lid 1: is terbeschikkingstelling mogelijk? -/
@[artikel "37a" 1]
def TbsZaak.mogelijk (z : TbsZaak) : Bool :=
  z.veiligheidEist && z.stoornisTijdensFeit &&
    (z.straf.jarenOfMeer 4 || (z.elders.isNone && aangewezenLichterFeit z.artikel z.lid) ||
      z.elders.any (·.aangewezen))

/-- Een advies over de verdachte (art. 37a lid 3, 38m lid 4 en 77s lid 2). -/
structure Gedragsadvies where
  aantalDeskundigen : Nat
  verschillendeDisciplines : Bool
  metPsychiater : Bool
  /-- Met redenen omkleed, gedagtekend en ondertekend. -/
  inOrde : Bool
  /-- Dagen tussen de dagtekening en het begin van de zitting. -/
  oudheidDagen : Nat
  instemmingOmEnVerdachte : Bool := false
  deriving DecidableEq, Repr

/-- Is het advies vers genoeg? Ouder dan een jaar mag alleen met instemming van het openbaar ministerie en de verdachte.
Een jaar is hier 365 dagen. -/
@[artikel "37a" 3, artikel "38m" 4, artikel "77s" 2, artikel "77w" 2]
def Gedragsadvies.bruikbaar (a : Gedragsadvies) : Bool :=
  a.inOrde && (decide (a.oudheidDagen ≤ 365) || a.instemmingOmEnVerdachte)

/-- Art. 37a lid 3 en 4: mag de rechter tbs opleggen met dit advies? Er zijn twee deskundigen van verschillende disciplines
nodig, onder wie een psychiater. Weigert de verdachte mee te werken, dan vervalt die eis. -/
@[artikel "37a" 3, artikel "37a" 4]
def art37a_adviesVoldoende (a : Option Gedragsadvies) (weigertMedewerking : Bool) : Bool :=
  weigertMedewerking ||
    a.any fun a => a.bruikbaar && decide (2 ≤ a.aantalDeskundigen) && a.verschillendeDisciplines && a.metPsychiater

/-- Weigeren helpt niet: zonder enig advies kan tbs nog steeds worden opgelegd. -/
theorem art37a_weigeren : art37a_adviesVoldoende none true = true := rfl

/-- Art. 37a lid 2: naast tbs kan de rechter van straf afzien, ook als het feit wel kan worden toegerekend. Bij
ontoerekenbaarheid is er geen straf mogelijk (art. 39). -/
@[artikel "37a" 2]
def art37a_lid2_strafErnaast (toerekenbaar rechterZietAf : Bool) : Bool := toerekenbaar && !rechterZietAf

/-- Art. 37a lid 5: waarmee de rechter rekening houdt. -/
@[artikel "37a" 5]
inductive TbsOverweging where
  | overigeAdviezen
  | ernstFeit
  | eerdereVeroordelingen
  deriving DecidableEq, Repr

/-- De procedure om medische gegevens van een weigerende verdachte te gebruiken (art. 37a lid 6–9). -/
@[artikel "37a" 6]
structure GegevensWeigeraar where
  /-- Verdenking van een misdrijf tegen het lichaam als bedoeld in art. 38e. -/
  misdrijfTegenLichaam : Bool
  weigertElkOnderzoek : Bool
  /-- Lid 6: de officier van justitie gelast een advies van de multidisciplinaire commissie. -/
  lastOfficier : Bool
  /-- Lid 6: het gemotiveerde advies kwam na zoveel dagen; de termijn is 30 dagen. -/
  adviesNaDagen : Nat
  /-- Lid 7: schriftelijke machtiging van de penitentiaire kamer, op vordering van de officier. -/
  machtigingPenitentiaireKamer : Bool
  /-- Lid 8: de kamer hoorde de verdachte vooraf. -/
  verdachteGehoord : Bool
  /-- Lid 8: de beslissing van de kamer is onherroepelijk. -/
  onherroepelijk : Bool
  deriving DecidableEq, Repr

/-- Art. 37a lid 6: heeft de commissie op tijd geadviseerd? Aan overschrijding verbindt de wet geen gevolg. -/
@[artikel "37a" 6]
def GegevensWeigeraar.opTijd (g : GegevensWeigeraar) : Bool := decide (g.adviesNaDagen ≤ 30)

/-- Art. 37a lid 6–8: mogen de deskundigen de gegevens gebruiken? -/
@[artikel "37a" 6, artikel "37a" 7, artikel "37a" 8]
def GegevensWeigeraar.gebruikToegestaan (g : GegevensWeigeraar) : Bool :=
  g.misdrijfTegenLichaam && g.weigertElkOnderzoek && g.lastOfficier && g.machtigingPenitentiaireKamer &&
    g.verdachteGehoord && g.onherroepelijk

/-- Art. 37a lid 7: "de penitentiaire kamer van het gerechtshof Arnhem-Leeuwarden". Art. 67 Wet op de rechterlijke organisatie geeft deze taak aan een
kamer zonder naam. `voorzitterVoegtToe`: de voorzitter voegt twee deskundige leden toe. -/
@[artikel "37a" 7]
def art37a_lid7_kamer (voorzitterVoegtToe : Bool) : WetOpDeRechterlijkeOrganisatie.Kamer :=
  WetOpDeRechterlijkeOrganisatie.Tenuitvoerleggingstaak.lastMedischeGegevens.kamer voorzitterVoegtToe

/-- **Eén hof beslist voor het hele land over medische gegevens van een weigerende verdachte.** Of er deskundigen meebeslissen, bepaalt de voorzitter. -/
theorem art37a_lid7_eenHof (v : Bool) : (art37a_lid7_kamer v).alleenHof = some .arnhemLeeuwarden ∧
    ((art37a_lid7_kamer v).samenstelling.anderen = if v then 2 else 0) := by cases v <;> decide

/-- Art. 37a lid 8: het beroep van het openbaar ministerie tegen een afwijzing. Art. 446 Wetboek van Strafvordering geldt; de penitentiaire kamer
is een kamer van het gerechtshof, dus beslist zij in hoogste feitelijke aanleg. -/
@[artikel "37a" 8]
def art37a_lid8_beroepOM (afgewezen : Bool) : Option WetboekVanStrafvordering.BeroepOM :=
  WetboekVanStrafvordering.art446_beroep afgewezen false true true

example : art37a_lid8_beroepOM true = some .cassatie := by decide

/-- Art. 37a lid 8: gezondheidsgegevens worden vernietigd binnen negentig dagen na een onherroepelijke afwijzing, of na de
mededeling dat er geen vordering komt. -/
@[artikel "37a" 8]
def art37a_lid8_vernietigenBinnenDagen : Nat := 90

/-- Art. 37a lid 9: de commissie: twee artsen onder wie een psychiater, een gedragsdeskundige en twee juristen. De
voorzitter is arts en psychiater. -/
@[artikel "37a" 9]
def art37a_lid9_samenstelling (artsen psychiaters gedragsdeskundigen juristen : Nat) (voorzitterPsychiater : Bool) : Bool :=
  artsen == 2 && decide (1 ≤ psychiaters) && gedragsdeskundigen == 1 && juristen == 2 && voorzitterPsychiater

/-- De twee vormen van tbs: met verpleging van overheidswege (art. 37b) of met voorwaarden (art. 38). -/
inductive TbsVorm where
  | verpleging
  | voorwaarden
  deriving DecidableEq, Repr

/-- Art. 37b lid 1 en 38 lid 1: eist de veiligheid verpleging, dan kan de rechter die bevelen; geeft hij dat bevel niet, dan
stelt hij voorwaarden. -/
@[artikel "37b" 1, artikel "38" 1]
def tbsVorm (veiligheidEistVerpleging rechterBeveelt : Bool) : TbsVorm :=
  if veiligheidEistVerpleging && rechterBeveelt then .verpleging else .voorwaarden

/-- Art. 37b lid 2: een advies over het begin van de verpleging kan als er ook gevangenisstraf is opgelegd. -/
@[artikel "37b" 2]
def art37b_lid2_adviesMogelijk (vorm : TbsVorm) (gevangenisstrafErnaast : Bool) : Bool :=
  vorm == .verpleging && gevangenisstrafErnaast

/-- Tbs met voorwaarden (art. 38 en 38a). -/
@[artikel "38"]
structure TbsMetVoorwaarden where
  /-- Lid 2: een instelling heeft opdracht hulp en steun te geven. -/
  instellingAangewezen : Bool
  /-- Lid 5: de verdachte heeft zich tot elke voorwaarde bereid verklaard. -/
  bereidVerklaard : Bool
  /-- De vrijheidsstraf ernaast, in dagen. -/
  vrijheidsstraf : Nat := 0
  /-- Lid 4: de aard van de zorg staat in de uitspraak. -/
  zorgVastgelegd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 38 lid 2–5: is de oplegging in orde? De straf ernaast is hoogstens vijf jaar; boven drie jaar moet de zorg in de
uitspraak staan. -/
@[artikel "38" 2, artikel "38" 3, artikel "38" 4, artikel "38" 5]
def TbsMetVoorwaarden.inOrde (t : TbsMetVoorwaarden) : Bool :=
  t.instellingAangewezen && t.bereidVerklaard && decide (t.vrijheidsstraf ≤ jaar 5) &&
    (decide (t.vrijheidsstraf ≤ jaar 3) || t.zorgVastgelegd)

/-- Art. 38 lid 1 (tweede zin), 38 lid 5 en 38a lid 1: voorwaarden bij tbs. De eerste geldt altijd, de andere vragen
bereidheid. -/
@[artikel "38" 1, artikel "38a" 1, artikel "38a" 2]
inductive TbsVoorwaarde where
  /-- Meewerken aan het vaststellen van de identiteit; algemene voorwaarde. -/
  | identificatie
  /-- Opneming in een instelling die aan de eisen voldoet. -/
  | opneming
  | behandeling
  | geneesmiddelen
  | anderGedrag
  deriving DecidableEq, Repr

/-- Art. 38 lid 5: is bereidheid nodig? Interpretatiekeuze: niet voor de algemene voorwaarde, omdat die uit de wet volgt en
niet door de rechter wordt gesteld. -/
@[artikel "38" 5]
def TbsVoorwaarde.vraagtBereidheid : TbsVoorwaarde → Bool
  | .identificatie => false
  | _ => true

/-- Art. 38 lid 6 en 7: dadelijke uitvoerbaarheid kan alleen bij tbs met voorwaarden. Het bevel gaat in bij aanhouding, of
als een andere vrijheidsbeneming in dezelfde zaak eindigt. -/
@[artikel "38" 6, artikel "38" 7]
def art38_lid6_dadelijkUitvoerbaar (vorm : TbsVorm) (rechterBeveelt : Bool) : Bool := vorm == .voorwaarden && rechterBeveelt

/-- Een lopende terbeschikkingstelling, voor de duur (art. 38d–38j). -/
structure Tbs where
  /-- Er is een bevel tot verpleging (art. 37b), of alsnog een (art. 6:6:10 lid 1 onder e Wetboek van Strafvordering). -/
  verpleging : Bool
  /-- Opgelegd voor een misdrijf tegen de onaantastbaarheid van het lichaam. -/
  misdrijfTegenLichaam : Bool
  deriving DecidableEq, Repr

/-- Art. 38e lid 1 en 2: de langste totale duur in jaren. `none`: niet in tijd beperkt. Verpleging duurt hoogstens vier jaar,
tenzij het om een misdrijf tegen het lichaam gaat; tbs met voorwaarden hoogstens negen jaar. -/
@[artikel "38e" 1, artikel "38e" 2]
def Tbs.maximumJaren (t : Tbs) : Option Nat :=
  if t.verpleging then (if t.misdrijfTegenLichaam then none else some 4) else some 9

/-- Art. 38e lid 2: een latere beslissing kan verpleging brengen (art. 6:6:10 lid 1 Wetboek van Strafvordering). -/
@[artikel "38e" 2]
def Tbs.na (t : Tbs) (b : WetboekVanStrafvordering.TbsBeslissing) : Tbs := { t with verpleging := t.verpleging || b.metVerpleging }

/-- **Alsnog verplegen verandert het maximum.** Zonder geweldsmisdrijf zakt het maximum van negen naar vier jaar; na een geweldsmisdrijf
verdwijnt het. -/
theorem Tbs.alsnogVerpleging :
    ((Tbs.mk false false).na .alsnogVerpleging).maximumJaren = some 4 ∧ ((Tbs.mk false true).na .alsnogVerpleging).maximumJaren = none := by decide

/-- **Tbs zonder geweldsmisdrijf duurt met voorwaarden langer dan met verpleging.** Negen jaar tegen vier. -/
theorem Tbs.voorwaardenLanger :
    (Tbs.mk true false).maximumJaren = some 4 ∧ (Tbs.mk false false).maximumJaren = some 9 := by decide

/-- Art. 38d en 38e lid 3: hoe lang de tbs na deze verlengingen (elk een of twee jaar) duurt. `none`: een verlenging is niet
toegestaan. De eerste termijn is twee jaar. Art. 38j herhaalt de verlenging met een of twee jaar bij voorwaardelijke
beëindiging van de verpleging. -/
@[artikel "38d" 1, artikel "38d" 2, artikel "38e" 3, artikel "38j"]
def Tbs.duurJaren (t : Tbs) (verlengingen : List Nat) (veiligheidEist : Bool := true) : Option Nat :=
  let totaal := 2 + verlengingen.sum
  if verlengingen.all (fun j => j == 1 || j == 2) && (verlengingen.isEmpty || veiligheidEist) &&
      t.maximumJaren.all (fun m => decide (totaal ≤ m)) then some totaal else none

/-- Een gemaximeerde tbs met verpleging kan één keer met twee jaar worden verlengd, of twee keer met een. -/
example : (Tbs.mk true false).duurJaren [2] = some 4 ∧ (Tbs.mk true false).duurJaren [1, 1] = some 4 ∧
    (Tbs.mk true false).duurJaren [2, 1] = none ∧ (Tbs.mk true true).duurJaren [2, 2, 2, 2, 2] = some 12 := by decide

/-! ## Art. 38m–38p: inrichting voor stelselmatige daders -/

/-- Een verdachte voor wie de ISD-maatregel wordt gevorderd. -/
structure StelselmatigeDader where
  vorderingOM : Bool
  /-- Lid 1 onder 1°: het misdrijf, voor de vraag of voorlopige hechtenis is toegelaten. -/
  misdrijf : WetboekVanStrafvordering.Art67_Misdrijf
  straf : Strafbedreiging
  /-- Lid 1 onder 2° en lid 7: onherroepelijke veroordelingen voor een misdrijf in de vijf jaar ervoor tot een
  vrijheidsstraf, vrijheidsbenemende of vrijheidsbeperkende maatregel of taakstraf, ook in de Europese Unie, en
  strafbeschikkingen met een taakstraf. -/
  veroordelingenVijfJaar : Nat
  /-- Het feit is begaan nadat die straffen waren uitgevoerd. -/
  naTenuitvoerlegging : Bool
  ernstigRecidivegevaar : Bool
  /-- Lid 1 onder 3°. -/
  veiligheidEist : Bool
  /-- Lid 4 en 5: het advies, of `weigertMedewerking`. -/
  advies : Option Gedragsadvies := none
  weigertMedewerking : Bool := false
  deriving DecidableEq, Repr

/-- Art. 38m lid 1, 4, 5 en 7: kan de rechter de maatregel opleggen? Voorlopige hechtenis is toegelaten in de gevallen van
art. 67 lid 1 Wetboek van Strafvordering. -/
@[artikel "38m" 1, artikel "38m" 4, artikel "38m" 5, artikel "38m" 7]
def StelselmatigeDader.mogelijk (d : StelselmatigeDader) : Bool :=
  d.vorderingOM && WetboekVanStrafvordering.art67_lid1_toegelaten d.misdrijf
      ((d.straf.gevangenisstraf.map (·.maximum / maand 1)).getD 0) && decide (3 ≤ d.veroordelingenVijfJaar) && d.naTenuitvoerlegging &&
    d.ernstigRecidivegevaar && d.veiligheidEist && (d.weigertMedewerking || d.advies.any (·.bruikbaar))

/-- Art. 38m lid 2 en 3: waarop de maatregel is gericht. Hulp bij verslaving of andere problematiek alleen als die er is. -/
@[artikel "38m" 2, artikel "38m" 3]
def art38m_doelen (verslavingOfAndereProblematiek : Bool) : List String :=
  ["beveiliging van de maatschappij", "beëindiging van de recidive"] ++
    if verslavingOfAndereProblematiek then ["bijdragen aan de oplossing van de problematiek"] else []

/-- Art. 38m lid 6: de rechter weegt adviezen en eerdere veroordelingen; dezelfde overwegingen als bij tbs, zonder de ernst
van het feit. -/
@[artikel "38m" 6]
def art38m_lid6_weegt : TbsOverweging → Bool
  | .ernstFeit => false
  | _ => true

/-- Art. 38n lid 1 en 2: de duur in dagen: hoogstens twee jaar vanaf het onherroepelijk worden; voorarrest aftrekken mag. -/
@[artikel "38n" 1, artikel "38n" 2]
def art38n_duur (opgelegd voorarrest : Nat) (rechterTrektAf : Bool) : Option Nat :=
  if jaar 2 < opgelegd then none else some (if rechterTrektAf then opgelegd - voorarrest else opgelegd)

/-- Art. 38n lid 3: een tussentijdse beoordeling kan de rechter ambtshalve doen, of op verzoek van het openbaar ministerie,
de verdachte of de raadsman. -/
@[artikel "38n" 3]
inductive TussentijdseBeoordelingDoor where
  | ambtshalve | openbaarMinisterie | verdachte | raadsman
  deriving DecidableEq, Repr

/-- De voorwaardelijke ISD-maatregel (art. 38p). -/
@[artikel "38p"]
structure VoorwaardelijkeIsd where
  /-- Lid 2, in dagen. -/
  proeftijd : Nat
  /-- Lid 5: opname ter behandeling, in dagen; `none` zonder die voorwaarde. -/
  opname : Option Nat := none
  bereidTotBehandeling : Bool := false
  deriving DecidableEq, Repr

/-- Art. 38p lid 1, 2 en 5: is de voorwaardelijke maatregel in orde? Proeftijd hoogstens drie jaar, opname hoogstens twee
jaar en alleen met instemming. -/
@[artikel "38p" 1, artikel "38p" 2, artikel "38p" 5]
def VoorwaardelijkeIsd.inOrde (v : VoorwaardelijkeIsd) : Bool :=
  decide (v.proeftijd ≤ jaar 3) && v.opname.all fun d => decide (d ≤ jaar 2) && v.bereidTotBehandeling

/-- Art. 38p lid 3, 4 en 6: de voorwaarden: geen strafbaar feit, meewerken aan identificatie, en de gestelde
gedragsvoorwaarden. -/
@[artikel "38p" 3, artikel "38p" 4, artikel "38p" 6]
def art38p_voldoet (nieuwStrafbaarFeit werktMeeIdentificatie gedragsvoorwaardenNageleefd : Bool) : Bool :=
  !nieuwStrafbaarFeit && werktMeeIdentificatie && gedragsvoorwaardenNageleefd

/-! ## Art. 38v–38z: vrijheidsbeperking en langdurig toezicht -/

/-- Art. 38v lid 2: wat de vrijheidsbeperkende maatregel kan inhouden. -/
@[artikel "38v" 2]
inductive Vrijheidsbeperking where
  /-- a -/ | gebiedsverbod
  /-- b -/ | contactverbod
  /-- c -/ | locatiegebod
  /-- d -/ | meldplicht
  deriving DecidableEq, Repr

/-- Art. 38v lid 1, 3 en 5: kan de maatregel worden opgelegd, voor zoveel dagen? Bij veroordeling of toepassing van art. 9a,
ter beveiliging van de maatschappij of om strafbare feiten te voorkomen, hoogstens vijf jaar, ook naast straf. -/
@[artikel "38v" 1, artikel "38v" 3, artikel "38v" 5]
def art38v_mogelijk (veroordeeldOfArt9a beveiligingOfVoorkoming : Bool) (duur : Nat) : Bool :=
  veroordeeldOfArt9a && beveiligingOfVoorkoming && decide (duur ≤ jaar 5)

/-- Art. 38v lid 4: dadelijk uitvoerbaar bij ernstig gevaar voor een nieuw strafbaar feit of belastend gedrag tegen bepaalde
personen. Ruimer dan art. 14e, dat een misdrijf tegen het lichaam eist. -/
@[artikel "38v" 4]
def art38v_lid4_dadelijkUitvoerbaar (gevaarStrafbaarFeit gevaarBelastendGedrag : Bool) : Bool :=
  gevaarStrafbaarFeit || gevaarBelastendGedrag

/-- Art. 38w lid 1–4: de vervangende hechtenis die in totaal wordt uitgevoerd na zoveel overtredingen: per keer hoogstens de
bepaalde duur (minstens drie dagen), samen hoogstens zes maanden. De maatregel zelf loopt door. -/
@[artikel "38w" 1, artikel "38w" 2, artikel "38w" 3, artikel "38w" 4]
def art38w_totaal (perKeer overtredingen : Nat) : Option Nat :=
  if perKeer < 3 then none else some (min (perKeer * overtredingen) (maand 6))

/-- **Na zes maanden is de stok achter de deur op.** Bij twee weken per keer levert de dertiende overtreding nog twaalf dagen
op en de veertiende niets meer. -/
theorem art38w_uitgeput : art38w_totaal 14 12 = some 168 ∧ art38w_totaal 14 13 = some 180 ∧
    art38w_totaal 14 14 = some 180 := by decide

/-- Een veroordeling waarbij de maatregel van art. 38z kan worden opgelegd. -/
structure LangdurigToezicht where
  artikel : Artikelnr
  lid : Nat := 1
  straf : Strafbedreiging
  /-- a: tbs, met of zonder verpleging. -/
  tbs : Bool := false
  /-- Veroordeeld tot gevangenisstraf, ook als een deel voorwaardelijk is. -/
  gevangenisstraf : Bool := false
  misdrijfTegenLichaam : Bool := false
  /-- c: een terroristisch misdrijf (art. 83) of voorbereiding daarvan (art. 83b). -/
  terroristisch : Bool := false
  deriving DecidableEq, Repr

/-- Art. 38z lid 1: kan de maatregel worden opgelegd? `veiligheidEist`: ter bescherming van anderen of de algemene
veiligheid. Van art. 317 telt alleen lid 1. -/
@[artikel "38z" 1]
def LangdurigToezicht.mogelijk (z : LangdurigToezicht) (veiligheidEist : Bool) : Bool :=
  veiligheidEist && (z.tbs || (z.gevangenisstraf &&
    ((z.misdrijfTegenLichaam && z.straf.jarenOfMeer 4) || z.terroristisch ||
      srs!"251 t/m 253, 273f".bevat z.artikel || (z.artikel == sr!"317" && z.lid == 1))))

/-- Art. 38z lid 2: bij een vordering hoort een recent, gemotiveerd en ondertekend reclasseringsadvies. Legt de rechter de
maatregel ambtshalve op, dan eist de wet geen advies. -/
@[artikel "38z" 2]
def art38z_lid2_adviesNodig (opVordering : Bool) : Bool := opVordering

/-- **Langdurig toezicht kan al bij grooming, waarop maar twee jaar staat.** Bij een gewoon misdrijf tegen het lichaam is vier jaar nodig. Een
kindersekspop (art. 253a, vier jaar) telt niet mee, want de reeks "251 tot en met 253" stopt ervoor. -/
theorem LangdurigToezicht.seksueleMisdrijven :
    let z (a : Artikelnr) (jaren : Nat) : LangdurigToezicht :=
      { artikel := a, straf := gevangenisOfBoete (jaar jaren) .vierde, gevangenisstraf := true }
    (z sr!"251" 2).mogelijk true = true ∧ ({ z sr!"300" 3 with misdrijfTegenLichaam := true } : LangdurigToezicht).mogelijk true = false ∧
    (z sr!"253a" 4).mogelijk true = false := by decide

/-- Art. 38z noemt de tbs, maar niet de plaatsing in een ISD-inrichting: bij een veelpleger zonder gevangenisstraf kan de
maatregel niet. -/
theorem LangdurigToezicht.zonderStrafOfTbs (z : LangdurigToezicht) (v : Bool) (h : z.tbs = false)
    (hg : z.gevangenisstraf = false) : z.mogelijk v = false := by simp [LangdurigToezicht.mogelijk, h, hg]

end Wetgeving.WetboekVanStrafrecht
