import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verkrijging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Inbewaringstelling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.VoorwaardenEnKeuze

/-!
# Burgerlijk Wetboek Boek 6: nakomen, toerekenen en kwijting

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 6:30 lid 1 en 2: de derde mag nakomen tenzij de verbintenis daartegen
is gericht. Weigering met goedvinden van de schuldenaar brengt de schuldeiser
niet in verzuim. De tweede uitkomst zegt of de weigering van dit aanbod verzuim kan opleveren.
Voor het bestaan van verzuim gelden verder de voorwaarden van art. 6:58. -/
@[artikel "6:30" 1, artikel "6:30" 2]
def art6_30_derdenaanbod (inhoudOfStrekkingVerzetZich geweigerd goedvindenSchuldenaar : Bool) :
    Bool × Bool :=
  (!inhoudOfStrekkingVerzetZich, !inhoudOfStrekkingVerzetZich && geweigerd && !goedvindenSchuldenaar)

/-- Goedvinden van de schuldenaar sluit zijn beroep op schuldeisersverzuim uit.
De wettelijk geregelde gevolgen ten behoeve van een derde met gerechtvaardigd
belang volgen afzonderlijk uit art. 6:73. -/
theorem art6_30_en_73_derde :
    art6_30_derdenaanbod false true false = (true, true) ∧
    art6_30_derdenaanbod false true true = (true, false) ∧
    art6_30_derdenaanbod true true false = (false, false) ∧
    art6_73_overeenkomstig true true true 66 = true := by decide

/-- Art. 6:31: bij betaling aan een onbekwame schuldeiser is de betaling
bevrijdend voor het werkelijke voordeel of het deel dat onder de wettelijke
vertegenwoordiger kwam. Het bedrag omvat die delen zonder dubbeltelling. -/
@[artikel "6:31"]
def art6_31_bevrijd (bekwaam : Bool) (betaald voordeelOfBijVertegenwoordiger : Nat) : Nat :=
  if bekwaam then betaald else min betaald voordeelOfBijVertegenwoordiger

/-- Art. 6:32: een onbevoegd ontvangen betaling bevrijdt voor zover de bevoegde
de betaling bekrachtigde of erdoor is gebaat. -/
@[artikel "6:32"]
def art6_32_bevrijd (ontvangerBevoegd : Bool) (betaald bekrachtigdOfGebaat : Nat) : Nat :=
  if ontvangerBevoegd then betaald else min betaald bekrachtigdOfGebaat

/-- Art. 6:33: wie als gevolg van betaling in weerwil van beslag of andere
onbevoegdheid gedwongen opnieuw betaalt, heeft verhaal op de schuldeiser. -/
@[artikel "6:33"]
def art6_33_verhaal (betalingInWeerwilVanBeletsel : Bool) (daardoorOpnieuwBetaald : Nat) : Nat :=
  if betalingInWeerwilVanBeletsel then daardoorOpnieuwBetaald else 0

/-- Bij betaling aan een onbekwame zonder voordeel ontstaat geen bevrijding.
Bij betaling aan een onbevoegde kan bekrachtiging een deel van de schuld doen
tenietgaan. De gedwongen tweede betaling kan worden verhaald. -/
theorem art6_31_tot_33_betaling :
    art6_31_bevrijd false 1000 0 = 0 ∧ art6_31_bevrijd false 1000 200 = 200 ∧
    art6_32_bevrijd false 1000 400 = 400 ∧ art6_32_bevrijd true 1000 0 = 1000 ∧
    art6_33_verhaal false 1000 = 0 ∧ art6_33_verhaal true 1000 = 1000 := by decide

/-- Art. 6:34 lid 1 en 2: redelijke gronden voor betaling aan de ontvanger
beschermen de betaler. Bij verlies van bevoegdheid met terugwerkende kracht
is de betaling tegenwerpelijk, tenzij het voorzienbare verlies had moeten weerhouden. -/
@[artikel "6:34" 1, artikel "6:34" 2]
inductive BeschermingBetaling where
  | onbevoegdeOntvanger (redelijkeGrond : Bool)
  | verliesMetTerugwerkendeKracht (voorzienbaarheidHadMoetenWeerhouden : Bool)

/-- Art. 6:34: of een betaling aan de werkelijke gerechtigde kan worden tegengeworpen. -/
@[artikel "6:34" 1, artikel "6:34" 2]
def BeschermingBetaling.geldt : BeschermingBetaling → Bool
  | .onbevoegdeOntvanger redelijk => redelijk
  | .verliesMetTerugwerkendeKracht voorzienbaar => !voorzienbaar

/-- Art. 6:35 lid 1 en 2 en 6:36: bescherming van de betalende derde en van de
schuldenaar wordt afzonderlijk getoetst. In de beschermde gevallen heeft de ware
gerechtigde verhaal op wie zonder recht ontving. -/
@[artikel "6:35" 1, artikel "6:35" 2, artikel "6:36"]
def art6_35_en_36_bescherming (voorDerde voorSchuldenaar : BeschermingBetaling)
    (ontvangenZonderRecht : Nat) : Bool × Bool × Nat :=
  (voorDerde.geldt, voorSchuldenaar.geldt,
    if voorDerde.geldt || voorSchuldenaar.geldt then ontvangenZonderRecht else 0)

/-- Art. 6:37 naast art. 6:52: ook zonder tegenvordering kan de schuldenaar
opschorten bij gegronde twijfel aan wie moet worden betaald. -/
@[artikel "6:37"]
def art6_37_magOpschorten (redelijkeTwijfel : Bool) : Bool := redelijkeTwijfel

/-- De derde kan worden beschermd terwijl de schuldenaar dat zelf niet is.
De ware gerechtigde kan de onbevoegde ontvanger aanspreken. Gegronde twijfel
biedt vóór betaling een eigen opschortingsgrond. -/
theorem art6_34_tot_37_werkelijkeGerechtigde :
    art6_35_en_36_bescherming (.onbevoegdeOntvanger true) (.onbevoegdeOntvanger false) 700 = (true, false, 700) ∧
    art6_35_en_36_bescherming (.verliesMetTerugwerkendeKracht true) (.onbevoegdeOntvanger false) 700 = (false, false, 0) ∧
    art6_37_magOpschorten true = true ∧
    (Opschortingsgrond.algemeen false true).magOpschorten {} = false := by decide

/-- Art. 6:40: een tijdsbepaling kan door faillissement, schuldsanering, het
uitblijven van toegezegde zekerheid of een toerekenbare ontoereikende vermindering
van zekerheid niet langer worden ingeroepen. -/
@[artikel "6:40"]
def art6_40_tijdsbepalingVervalt (faillissementOfSchuldsanering zekerheidToegezegdMaarNietVerschaft
    zekerheidToerekenbaarVerminderd nogVoldoende : Bool) : Bool :=
  faillissementOfSchuldsanering || zekerheidToegezegdMaarNietVerschaft ||
    (zekerheidToerekenbaarVerminderd && !nogVoldoende)

/-- Art. 6:38, 6:39 en 6:40: zonder tijdsbepaling zijn geven en vorderen direct
mogelijk. Met tijdsbepaling mag de schuldenaar behoudens een afwijkende regeling
eerder nakomen. Het verval uit art. 6:40 vervroegt de opeisbaarheid. -/
@[artikel "6:38", artikel "6:39" 1, artikel "6:39" 2, artikel "6:40"]
def art6_38_en_39_tijd (bepaald : Option Dag) (d : Dag)
    (vroegVoldoenUitgesloten vervallen : Bool) : Bool × Bool :=
  let opeisbaar := vervallen || bepaald.all (· ≤ d)
  (opeisbaar, opeisbaar || !vroegVoldoenUitgesloten)

/-- Een aflossing vóór de vervaldag wordt niet wegens haar tijdstip onverschuldigd.
Wordt de zekerheid toerekenbaar ontoereikend, dan mag ook al worden gevorderd. -/
theorem art6_38_tot_40_tijd (d : Dag) :
    art6_38_en_39_tijd none d true false = (true, true) ∧
    art6_38_en_39_tijd (some (d + 1)) d false false = (false, true) ∧
    art6_38_en_39_tijd (some (d + 1)) d true (art6_40_tijdsbepalingVervalt false false true false) = (true, true) ∧
    art6_38_en_39_tijd (some (d + 1)) d true (art6_40_tijdsbepalingVervalt false false true true) = (false, false) := by
  simp [art6_38_en_39_tijd, art6_40_tijdsbepalingVervalt]

/-- Art. 6:39 lid 2 met art. 6:203: een betaling voor de vervaldag
kan op die enkele grond niet als onverschuldigd worden teruggevraagd. -/
theorem art6_39_lid2_geenTerugvordering (d : Dag) (bedrag : Nat) :
    art6_203_terugvordering (art6_38_en_39_tijd (some (d + 1)) d false false).2
      (.geldsom bedrag) = none := by
  simp [art6_203_terugvordering, art6_38_en_39_tijd]

/-- Art. 6:41: bij een individueel bepaalde zaak telt de plaats bij het
ontstaan van de verbintenis; bij een soortzaak de bedrijfsplaats of woonplaats,
tenzij een plaats voor nakoming is bepaald. -/
@[artikel "6:41"]
def art6_41_afleverplaats {Plaats : Type} (bepaald plaatsZaakBijOntstaan bedrijfsplaats : Option Plaats)
    (woonplaats : Plaats) : Plaats :=
  bepaald.getD (plaatsZaakBijOntstaan.getD (bedrijfsplaats.getD woonplaats))

/-- Art. 6:42: wie onbevoegd over de afgeleverde zaak beschikte kan afgifte aan
de rechthebbende eisen bij gelijktijdig passend vervangend aanbod, zolang het
belang van de schuldeiser zich niet tegen teruggave verzet. -/
@[artikel "6:42"]
def art6_42_teruggave (onbevoegdBeschikt tegelijkPassendeAndereZaak belangSchuldeiserVerzetZich : Bool) : Bool :=
  onbevoegdBeschikt && tegelijkPassendeAndereZaak && !belangSchuldeiserVerzetZich

/-- Bij een individueel bepaalde zaak gaat de oorspronkelijke vindplaats vóór
de bedrijfsplaats. Zonder passend vervangend aanbod kan de onbevoegde
vervreemder geen afgifte aan de rechthebbende eisen. -/
theorem art6_41_en_42_aflevering :
    art6_41_afleverplaats none (some "opslag") (some "werkplaats") "woning" = "opslag" ∧
    art6_41_afleverplaats none (none : Option String) none "woning" = "woning" ∧
    art6_42_teruggave true false false = false ∧ art6_42_teruggave true true true = false ∧
    art6_42_teruggave true true false = true := by decide

/-- Art. 6:43: voor toerekening van een betaling worden alleen schulden bij
dezelfde schuldeiser meegegeven. Een hoger gewicht betekent een bezwarender
verbintenis. De aanvangsdag geeft de ouderdom. -/
@[artikel "6:43" 1, artikel "6:43" 2]
structure SchuldVoorToerekening where
  nummer : Nat
  openstaand : Nat
  opeisbaar : Bool
  gewicht : Nat
  ontstaan : Dag

/-- Art. 6:43 lid 2: bepaal de eerste rang van een schuld zonder aanwijzing. -/
@[artikel "6:43" 2]
def SchuldVoorToerekening.heeftVoorrangOfGelijkeRang (a b : SchuldVoorToerekening) : Bool :=
  if a.opeisbaar != b.opeisbaar then a.opeisbaar
  else if a.gewicht != b.gewicht then decide (b.gewicht ≤ a.gewicht)
  else decide (a.ontstaan ≤ b.ontstaan)

/-- Art. 6:43: wijs aan op de bij betaling bepaalde verbintenis. Zonder
aanwijzing komen opeisbare, daarna bezwarender en daarna oudere schulden eerst.
Binnen één rang wordt evenredig verdeeld. Afrondingsresten in centen en niet
aan een schuld toe te rekenen bedragen worden afzonderlijk teruggegeven. -/
@[artikel "6:43" 1, artikel "6:43" 2]
def art6_43_toerekenen (betaald : Nat) (schulden : List SchuldVoorToerekening)
    (aanwijzing : Option Nat) : List (Nat × Nat) × Nat :=
  let actief := schulden.filter (fun s => decide (0 < s.openstaand))
  let rangen : List (List SchuldVoorToerekening) := match aanwijzing with
    | some nr => [actief.filter (fun s => s.nummer == nr)]
    | none =>
      let opRang := actief.foldr voegIn []
      opRang.splitBy (fun a b => b.heeftVoorrangOfGelijkeRang a)
  let (regels, _) := rangen.foldl (fun (regels, beschikbaar) rang =>
    let bedragen := rang.map SchuldVoorToerekening.openstaand
    let toerekenbaar := min beschikbaar bedragen.sum
    let verdeling := (rang.map SchuldVoorToerekening.nummer).zip (evenredig toerekenbaar bedragen)
    (regels ++ verdeling.filter (fun regel => decide (0 < regel.2)), beschikbaar - toerekenbaar))
    (([] : List (Nat × Nat)), betaald)
  (regels, betaald - (regels.map Prod.snd).sum)
where
  voegIn (schuld : SchuldVoorToerekening) : List SchuldVoorToerekening → List SchuldVoorToerekening
    | [] => [schuld]
    | eerste :: rest =>
      if schuld.heeftVoorrangOfGelijkeRang eerste then schuld :: eerste :: rest
      else eerste :: voegIn schuld rest

/-- Bij gelijke ouderdom en bezwarendheid wordt evenredig verdeeld.
Een aanwijzing gaat voor op de wettelijke rangschikking. -/
theorem art6_43_evenredigOfAanwijzing :
    let a : SchuldVoorToerekening := ⟨1, 200, true, 1, 1⟩
    let b : SchuldVoorToerekening := ⟨2, 400, true, 1, 1⟩
    let c : SchuldVoorToerekening := ⟨3, 100, false, 9, 0⟩
    art6_43_toerekenen 300 [a, b, c] none = ([(1, 100), (2, 200)], 0) ∧
    art6_43_toerekenen 650 [a, b, c] none = ([(1, 200), (2, 400), (3, 50)], 0) ∧
    art6_43_toerekenen 300 [a, b, c] (some 3) = ([(3, 100)], 200) := by decide +kernel

/-- Art. 6:44 lid 1: geld komt eerst in mindering op de kosten, daarna op
verschenen rente en vervolgens op de hoofdsom met lopende rente. -/
@[artikel "6:44" 1]
def art6_44_rest (betaald kosten verschenenRente hoofdsomMetLopendeRente : Nat) : Nat × Nat × Nat :=
  (kosten - betaald, verschenenRente - (betaald - kosten),
    hoofdsomMetLopendeRente - (betaald - kosten - verschenenRente))

/-- Art. 6:44 lid 2 en 3: de schuldeiser mag een afwijkend toegerekende betaling
weigeren, of volledige aflossing van de hoofdsom zonder alle kosten en rente. -/
@[artikel "6:44" 2, artikel "6:44" 3]
def art6_44_magWeigeren (andereVolgorde volledigeHoofdsom alleKostenEnRente : Bool) : Bool :=
  andereVolgorde || (volledigeHoofdsom && !alleKostenEnRente)

/-- Eerst worden kosten en verschenen rente afgelost. De schuldeiser mag
weigeren wanneer de schuldenaar uitsluitend de hoofdsom volledig wil betalen. -/
theorem art6_44_volgorde :
    art6_44_rest 70 40 20 100 = (0, 0, 90) ∧ art6_44_rest 30 40 20 100 = (10, 20, 100) ∧
    art6_44_magWeigeren false true false = true ∧ art6_44_magWeigeren false true true = false := by decide

/-- Art. 6:45: voor een andere prestatie is toestemming vereist,
ook als zij dezelfde of een hogere waarde heeft. -/
@[artikel "6:45"]
def art6_45_bevrijdend (prestatieVerschuldigd toestemming : Bool) : Bool :=
  prestatieVerschuldigd || toestemming

/-- Art. 6:46 lid 1 en 2: inontvangstneming van betaalpapier is vermoedelijk onder
voorbehoud van goede afloop. Een bestaand opschortingsrecht loopt door tot de
schuldeiser zekerheid heeft of redelijkerwijs had kunnen krijgen. -/
@[artikel "6:46" 1, artikel "6:46" 2]
def art6_46_betaalpapier (aangenomen afwijkendVoorbehoud : Bool)
    (grond : Opschortingsgrond) (beletsel : Opschortingsbeletsel)
    (zekerheidGoedeAfloopKonWordenVerkregen : Bool) : Bool × Bool :=
  (aangenomen && !afwijkendVoorbehoud,
    aangenomen && grond.magOpschorten beletsel && !zekerheidGoedeAfloopKonWordenVerkregen)

/-- Toestemming voor de vervangende prestatie kan bevrijden. Bij betaalpapier houdt
het bestaande opschortingsrecht op zodra zekerheid kon worden verkregen. -/
theorem art6_45_en_46_betaalpapier :
    let g := Opschortingsgrond.algemeen true true
    art6_45_bevrijdend false false = false ∧ art6_45_bevrijdend false true = true ∧
    art6_46_betaalpapier true false g {} false = (true, true) ∧
    art6_46_betaalpapier true false g {} true = (true, false) := by decide

/-- Art. 6:47 lid 1 en 2: de betaler draagt de kosten van betaling, degene die
baat heeft bij afgifte van de kwitantie de kosten daarvan. -/
@[artikel "6:47" 1, artikel "6:47" 2]
def art6_47_kostenVoor (betaler begunstigde : Nat) (betalingskosten kwitantiekosten : Nat) : List (Nat × Nat) :=
  [(betaler, betalingskosten), (begunstigde, kwitantiekosten)]

/-- Art. 6:48 lid 1–3: bereken de plicht tot afgifte van kwitantie en bestaand
bewijsstuk en het recht om bij uitblijven van een verplichte kwitantie op te schorten. -/
@[artikel "6:48" 1, artikel "6:48" 2, artikel "6:48" 3]
def art6_48_kwitantie (afwijkingUitOvereenkomstGewoonteOfBillijkheid afgegeven bestaatBewijsstuk
    redelijkBelangBijBehoud aantekening : Bool) : Bool × Bool × Bool :=
  (!afwijkingUitOvereenkomstGewoonteOfBillijkheid,
    bestaatBewijsstuk && !(redelijkBelangBijBehoud && aantekening),
    !afwijkingUitOvereenkomstGewoonteOfBillijkheid && !afgegeven)

/-- De betaler draagt de kosten van betaling ook als een ander de kwitantie
bekostigt. Zonder bijschrijving kan een schuldeiser met een redelijk belang
het bewijsstuk niet behouden. -/
theorem art6_47_en_48_kwitantie :
    art6_47_kostenVoor 1 2 50 10 = [(1, 50), (2, 10)] ∧
    art6_48_kwitantie false false true true false = (true, true, true) ∧
    art6_48_kwitantie false true true true true = (true, false, false) := by decide

/-- Art. 6:49 lid 3: de aangeboden zekerheidsduur moet twintig jaar dekken, of
de kortere wettelijk relevante duur van de verwachte blootstelling aan een vordering. -/
@[artikel "6:49" 3]
def art6_49_zekerheidsduur (verwachteJaren aangebodenJaren : Nat) : Bool :=
  decide (min verwachteJaren 20 ≤ aangebodenJaren)

/-- Art. 6:49 lid 1–4: het waardepapier moet met kwijting worden afgegeven.
Behouden mag bij deelvoldoening of bij belang voor andere rechten, steeds met
aparte kwijting. Een losse kwijting volstaat alleen bij aantoonbaar waardeloos
of vernietigd papier of toereikende zekerheid. -/
@[artikel "6:49" 1, artikel "6:49" 2, artikel "6:49" 3, artikel "6:49" 4]
def art6_49_magOpschorten (vorm : Vorderingsvorm) (geheelVoldaan nodigVoorAndereRechten
    papierAfgegeven opPapierKwijting losseKwijting papierVernietigdOfWaardeloos : Bool)
    (verwachteJaren : Nat) (aangebodenJaren : Option Nat) : Bool :=
  vorm != .opNaam && !((papierAfgegeven && opPapierKwijting) ||
    ((!geheelVoldaan || nodigVoorAndereRechten) && opPapierKwijting && losseKwijting) ||
    (losseKwijting && (papierVernietigdOfWaardeloos ||
      aangebodenJaren.any (art6_49_zekerheidsduur verwachteJaren))))

/-- Bij deelbetaling van orderpapier moet de schuldenaar zonder afgifte nog
steeds een aparte kwijting krijgen. Bij losse kwijting is voor acht jaren
blootstelling zeven jaar zekerheid onvoldoende. -/
theorem art6_49_orderpapier :
    art6_49_magOpschorten .aanOrder false false false true false false 8 none = true ∧
    art6_49_magOpschorten .aanOrder false false false true true false 8 none = false ∧
    art6_49_magOpschorten .aanOrder true false false false true false 8 (some 7) = true ∧
    art6_49_magOpschorten .aanOrder true false false false true false 8 (some 8) = false := by decide

/-- Art. 6:50: twee aangrenzende kwitanties voor gelijksoortige termijnen geven
een vermoeden voor de eerdere termijnen. Een kwitantie van de hoofdsom geeft
vermoeden van betaling van de rente en kosten. -/
@[artikel "6:50" 1, artikel "6:50" 2]
def art6_50_vermoedens (gelijksoortig tweeAchtereen hoofdkwitantie : Bool) : Bool × Bool :=
  (gelijksoortig && tweeAchtereen, hoofdkwitantie)

/-- Art. 6:51 lid 1 en 2: persoonlijke of zakelijke zekerheid is mogelijk.
De gekozen zekerheid moet de vordering en zo nodig rente en kosten behoorlijk
dekken en gemakkelijk uitwinbaar zijn. -/
@[artikel "6:51" 1, artikel "6:51" 2]
def art6_51_dekking (schuld renteEnKosten waarde : Nat) (grondVoorNevendekking gemakkelijkVerhaalbaar : Bool) : Bool :=
  gemakkelijkVerhaalbaar && decide (schuld + (if grondVoorNevendekking then renteEnKosten else 0) ≤ waarde)

/-- Art. 6:51 lid 3: de schuldenaar vult onvoldoende geworden zekerheid aan
of vervangt haar, tenzij de oorzaak aan de schuldeiser is toe te rekenen. -/
@[artikel "6:51" 3]
def art6_51_aanvullen (vroegerVoldoende nuVoldoende toegerekendAanSchuldeiser : Bool) : Bool :=
  vroegerVoldoende && !nuVoldoende && !toegerekendAanSchuldeiser

/-- Een kwitantie van alleen de hoofdsom dekt het bewijsvermoeden voor rente en
kosten. Als die posten door zekerheid gedekt moeten zijn, is een zekerheidsbedrag
ter grootte van alleen de hoofdsom onvoldoende. -/
theorem art6_50_en_51_nevenposten :
    art6_50_vermoedens true false true = (false, true) ∧
    art6_50_vermoedens true true false = (true, false) ∧
    art6_51_dekking 1000 50 1000 true true = false ∧
    art6_51_aanvullen true (art6_51_dekking 1000 50 1000 true true) false = true ∧
    art6_51_aanvullen true false true = false := by decide

end Wetgeving.BurgerlijkWetboek
