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

/-- Gaan beide over hetzelfde lid van art. 6:34? Of de ontvanger onbevoegd was of een ander met terugwerkende kracht
gerechtigd werd, is een feit van de betaling, en dus voor de derde en de schuldenaar gelijk ("die vereisten", art. 6:35 lid 2). -/
@[artikel "6:35" 2]
def BeschermingBetaling.zelfdeLid : BeschermingBetaling → BeschermingBetaling → Bool
  | .onbevoegdeOntvanger _, .onbevoegdeOntvanger _ | .verliesMetTerugwerkendeKracht _, .verliesMetTerugwerkendeKracht _ => true
  | _, _ => false

/-- Art. 6:34, 6:35 en 6:36: wie aan de verkeerde betaalde. Bij betaling door een derde
wordt voor hem en voor de schuldenaar nagegaan of aan de vereisten van art. 6:34 is
voldaan; voor de schuldenaar alsof hij zelf had betaald. -/
@[artikel "6:35" 1, artikel "6:35" 2, artikel "6:36"]
inductive BetalingAanVerkeerde where
  | doorSchuldenaar (b : BeschermingBetaling)
  | doorDerde (voorDerde voorSchuldenaar : BeschermingBetaling)

/-- Art. 6:35 lid 1: kan de derde die betaalde, de bevrijdende werking inroepen? -/
@[artikel "6:35" 1]
def BetalingAanVerkeerde.derdeBeschermd : BetalingAanVerkeerde → Bool
  | .doorSchuldenaar _ => false
  | .doorDerde voorDerde _ => voorDerde.geldt

/-- Art. 6:34 en 6:35 lid 2: kan de schuldenaar de bevrijdende werking inroepen? Bij
betaling door een derde alleen als aan de vereisten is voldaan voor de derde en "ook wat
hem betreft" voor de schuldenaar. Leeskeuze: "ook" en "die betaling" verwijzen naar lid 1,
dus beiden moeten eraan voldoen. Andere lezing: alleen de schuldenaar telt, ook als de
derde beter wist. -/
@[artikel "6:34" 1, artikel "6:34" 2, artikel "6:35" 2]
def BetalingAanVerkeerde.schuldenaarBeschermd : BetalingAanVerkeerde → Bool
  | .doorSchuldenaar b => b.geldt
  | .doorDerde voorDerde voorSchuldenaar => voorDerde.zelfdeLid voorSchuldenaar && voorDerde.geldt && voorSchuldenaar.geldt

/-- Art. 6:36: "In de gevallen, bedoeld in de twee voorgaande artikelen" heeft de ware
gerechtigde verhaal op wie de betaling zonder recht ontving. Dat is zo als de schuldenaar
of de derde de betaling aan hem kan tegenwerpen. -/
@[artikel "6:36"]
def BetalingAanVerkeerde.verhaalWareGerechtigde (b : BetalingAanVerkeerde) (ontvangenZonderRecht : Nat) : Nat :=
  if b.derdeBeschermd || b.schuldenaarBeschermd then ontvangenZonderRecht else 0

/-- Art. 6:37 naast art. 6:52: ook zonder tegenvordering kan de schuldenaar
opschorten bij gegronde twijfel aan wie moet worden betaald. -/
@[artikel "6:37"]
def art6_37_magOpschorten (redelijkeTwijfel : Bool) : Bool := redelijkeTwijfel

/-- De derde kan worden beschermd terwijl de schuldenaar dat zelf niet is, maar niet
andersom: wist de derde dat hij aan de verkeerde betaalde, dan is ook de schuldenaar
niet bevrijd. -/
theorem art6_35_ookWatHemBetreft (derde schuldenaar : BeschermingBetaling) :
    let goed := BeschermingBetaling.onbevoegdeOntvanger true
    let fout := BeschermingBetaling.onbevoegdeOntvanger false
    let uitkomst (b : BetalingAanVerkeerde) := (b.derdeBeschermd, b.schuldenaarBeschermd)
    uitkomst (.doorDerde goed fout) = (true, false) ∧ uitkomst (.doorDerde fout goed) = (false, false) ∧
    uitkomst (.doorDerde goed goed) = (true, true) ∧ uitkomst (.doorDerde goed (.verliesMetTerugwerkendeKracht false)) = (true, false) ∧
    uitkomst (.doorDerde (.verliesMetTerugwerkendeKracht false) (.verliesMetTerugwerkendeKracht false)) = (true, true) ∧
    uitkomst (.doorDerde (.verliesMetTerugwerkendeKracht false) (.verliesMetTerugwerkendeKracht true)) = (true, false) ∧
    ((BetalingAanVerkeerde.doorDerde derde schuldenaar).schuldenaarBeschermd = true →
      (BetalingAanVerkeerde.doorDerde derde schuldenaar).derdeBeschermd = true) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => ?_⟩
  simp only [BetalingAanVerkeerde.schuldenaarBeschermd, Bool.and_eq_true] at h
  exact h.1.2

/-- Betaalde de schuldenaar zelf op redelijke gronden 700 aan de verkeerde, dan haalt de
ware gerechtigde die 700 bij de ontvanger. Dat kan ook als een derde betaalde en alleen
die is beschermd. Is niemand beschermd, dan geeft art. 6:36 geen verhaal. -/
theorem art6_36_verhaal :
    let goed := BeschermingBetaling.onbevoegdeOntvanger true
    let fout := BeschermingBetaling.onbevoegdeOntvanger false
    (BetalingAanVerkeerde.doorSchuldenaar goed).verhaalWareGerechtigde 700 = 700 ∧
    (BetalingAanVerkeerde.doorSchuldenaar goed).derdeBeschermd = false ∧
    (BetalingAanVerkeerde.doorSchuldenaar fout).verhaalWareGerechtigde 700 = 0 ∧
    (BetalingAanVerkeerde.doorDerde goed fout).verhaalWareGerechtigde 700 = 700 ∧
    (BetalingAanVerkeerde.doorDerde fout goed).verhaalWareGerechtigde 700 = 0 := by decide

/-- Gegronde twijfel aan wie moet worden betaald, geeft vóór betaling een eigen
opschortingsgrond, ook zonder opeisbare tegenvordering. -/
theorem art6_37_twijfel :
    art6_37_magOpschorten true = true ∧ art6_37_magOpschorten false = false ∧
    (Opschortingsgrond.algemeen false true).magOpschorten {} = false := by decide

/-- Art. 6:40: een tijdsbepaling kan door faillissement, schuldsanering, het
uitblijven van toegezegde zekerheid of een toerekenbare ontoereikende vermindering
van zekerheid niet langer worden ingeroepen. -/
@[artikel "6:40"]
def art6_40_tijdsbepalingVervalt (faillissementOfSchuldsanering zekerheidToegezegdMaarNietVerschaft
    zekerheidToerekenbaarVerminderd nogVoldoende : Bool) : Bool :=
  faillissementOfSchuldsanering || zekerheidToegezegdMaarNietVerschaft ||
    (zekerheidToerekenbaarVerminderd && !nogVoldoende)

/-- Art. 6:38, 6:39 lid 1 en 6:40: kan nakoming worden gevorderd, en mag de schuldenaar
nakomen? Zonder tijdsbepaling kan beide direct. Met tijdsbepaling mag de schuldenaar
behoudens een afwijkende regeling eerder nakomen. Het verval uit art. 6:40 vervroegt
alleen de opeisbaarheid: "De schuldenaar" kan de tijdsbepaling niet meer inroepen, de
schuldeiser nog wel. Was vroeg voldoen uitgesloten, dan blijft dat zo. -/
@[artikel "6:38", artikel "6:39" 1, artikel "6:40"]
def art6_38_en_39_tijd (bepaald : Option Dag) (d : Dag)
    (vroegVoldoenUitgesloten vervallen : Bool) : Bool × Bool :=
  let tijdGekomen := bepaald.all (· ≤ d)
  (vervallen || tijdGekomen, tijdGekomen || !vroegVoldoenUitgesloten)

/-- Voor de vervaldag mag de schuldenaar in de regel al betalen, maar kan de schuldeiser
nog niet vorderen. Wordt de zekerheid toerekenbaar ontoereikend, dan kan de schuldeiser
wel al vorderen; was vroeg aflossen uitgesloten, dan krijgt de schuldenaar door zijn eigen
verval niet het recht dat alsnog te doen. -/
theorem art6_38_tot_40_tijd (d : Dag) (uitgesloten vervallen : Bool) :
    art6_38_en_39_tijd none d uitgesloten vervallen = (true, true) ∧
    art6_38_en_39_tijd (some d) d uitgesloten vervallen = (true, true) ∧
    art6_38_en_39_tijd (some (d + 1)) d false false = (false, true) ∧
    art6_38_en_39_tijd (some (d + 1)) d true (art6_40_tijdsbepalingVervalt false false true false) = (true, false) ∧
    art6_38_en_39_tijd (some (d + 1)) d false (art6_40_tijdsbepalingVervalt false false true false) = (true, true) ∧
    art6_38_en_39_tijd (some (d + 1)) d true (art6_40_tijdsbepalingVervalt false false true true) = (false, false) := by
  simp [art6_38_en_39_tijd, art6_40_tijdsbepalingVervalt]

/-- Elk van de drie gronden van art. 6:40 is op zichzelf genoeg. Verminderde zekerheid
telt alleen als dat aan de schuldenaar is toe te rekenen en de rest niet volstaat. -/
theorem art6_40_gronden (toegezegd verminderd voldoende : Bool) :
    art6_40_tijdsbepalingVervalt true toegezegd verminderd voldoende = true ∧
    art6_40_tijdsbepalingVervalt false true verminderd voldoende = true ∧
    art6_40_tijdsbepalingVervalt false false true false = true ∧
    art6_40_tijdsbepalingVervalt false false verminderd true = false ∧
    art6_40_tijdsbepalingVervalt false false false voldoende = false := by
  cases toegezegd <;> cases verminderd <;> cases voldoende <;> decide

/-- Art. 6:39 lid 2 met art. 6:203: wat na een betaling voor de vervaldag kan worden
teruggevorderd. "Betaling vóór de vervaldag geldt niet als onverschuldigd": de rechtsgrond
is de verbintenis zelf, niet de bevoegdheid om nu al te betalen. -/
@[artikel "6:39" 2]
def art6_39_lid2_terugvordering (verbintenisBestaat : Bool) (prestatie : PrestatieZonderRechtsgrond) :
    Option PrestatieZonderRechtsgrond :=
  art6_203_terugvordering verbintenisBestaat prestatie

/-- Wie voor de vervaldag betaalt, krijgt het niet terug, ook niet als hij nog niet
mocht betalen. Dat is anders als er geen verbintenis was, en ook als hij betaalde
voordat een opschortende voorwaarde was vervuld (art. 6:25). -/
theorem art6_39_lid2_geenTerugvordering (d : Dag) (prestatie : PrestatieZonderRechtsgrond) (uitgesloten : Bool) :
    art6_38_en_39_tijd (some (d + 1)) d uitgesloten false = (false, !uitgesloten) ∧
    art6_39_lid2_terugvordering true prestatie = none ∧
    art6_39_lid2_terugvordering false prestatie = some prestatie ∧
    art6_25_terugvordering (some (d + 1)) d d prestatie = some prestatie := by
  simp [art6_39_lid2_terugvordering, art6_203_terugvordering, art6_38_en_39_tijd, art6_25_terugvordering, Voorwaarde.werkt,
    Nat.not_succ_le_self]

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
aan een schuld toe te rekenen bedragen worden afzonderlijk teruggegeven.
Leeskeuze: wat na de aangewezen schuld overblijft, wordt niet vanzelf op andere schulden
toegerekend, want de aanwijzing gold voor de hele betaling. Andere lezing: voor de rest
ontbreekt een aanwijzing, zodat lid 2 geldt; reken de rest dan nog eens toe zonder aanwijzing. -/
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

/-- Ook een schuld van één cent telt mee: zij wordt voldaan voordat een jongere aan de beurt is. -/
theorem art6_43_eenCent :
    art6_43_toerekenen 3 [⟨1, 1, true, 1, 1⟩, ⟨2, 5, true, 1, 2⟩] none = ([(1, 1), (2, 2)], 0) := by decide +kernel

/-- Van 300 op een aangewezen schuld van 100 blijft 200 over, ook al staan er nog twee
schulden open. Volgens de andere lezing van art. 6:43 gaat die 200 naar rang over deze twee. -/
theorem art6_43_overschotNaAanwijzing :
    let a : SchuldVoorToerekening := ⟨1, 200, true, 1, 1⟩
    let b : SchuldVoorToerekening := ⟨2, 400, true, 2, 1⟩
    let c : SchuldVoorToerekening := ⟨3, 100, false, 9, 0⟩
    let rest := (art6_43_toerekenen 300 [a, b, c] (some 3)).2
    rest = 200 ∧ art6_43_toerekenen rest [a, b] none = ([(2, 200)], 0) := by decide +kernel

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

/-- Wie het betaalpapier niet aanneemt, ontvangt niets onder voorbehoud. Is bij het aannemen
anders bedongen, dan geldt het vermoeden van voorbehoud niet. -/
theorem art6_46_lid1_voorbehoud (g : Opschortingsgrond) (b : Opschortingsbeletsel) (anders zekerheid : Bool) :
    art6_46_betaalpapier false anders g b zekerheid = (false, false) ∧
    (art6_46_betaalpapier true true g b zekerheid).1 = false := by simp [art6_46_betaalpapier]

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

/-- Hoe bij de voldoening van een vordering aan toonder of order kwijting is gegeven
(art. 6:49). -/
@[artikel "6:49" 1, artikel "6:49" 2, artikel "6:49" 3]
structure Papierkwijting where
  /-- Lid 1: de schuldenaar eiste een kwijting op het papier. -/
  opPapierGeeist : Bool := true
  /-- Lid 1: de schuldenaar eiste afgifte van het papier. -/
  afgifteGeeist : Bool := true
  opPapierKwijting : Bool := false
  papierAfgegeven : Bool := false
  /-- Een afzonderlijke kwijting. -/
  losseKwijting : Bool := false
  /-- Lid 2: de hele vordering is voldaan. -/
  geheelVoldaan : Bool := true
  /-- Lid 2: de schuldeiser heeft het papier nog nodig om andere rechten uit te oefenen. -/
  nodigVoorAndereRechten : Bool := false
  /-- Lid 3: de schuldenaar verlangt bewijs of zekerheid bij een enkele losse kwijting. -/
  bewijsOfZekerheidVerlangd : Bool := true
  /-- Lid 3: aangetoond is dat het papier vernietigd of waardeloos is geworden. -/
  vernietigdOfWaardeloosAangetoond : Bool := false
  /-- Lid 3: het aantal jaren zekerheid, en hoe lang de schuldenaar nog aan een vordering blootstaat. -/
  zekerheidsjaren : Option Nat := none
  verwachteJaren : Nat := 20
  deriving DecidableEq, Repr

/-- Art. 6:49 lid 1–3: gaf de schuldeiser de kwijting die deze leden vragen? Lid 1: wat de
schuldenaar eiste, kwijting op het papier en afgifte. Lid 2: bij deelvoldoening of eigen
belang mag hij het papier houden, met een kwijting op het papier en een losse. Lid 3: een
losse kwijting is altijd genoeg, tenzij de schuldenaar bewijs of zekerheid verlangt en
geen van beide krijgt. Leeskeuze: vroeg hij alleen een kwijting op het papier en niet het
papier zelf, dan is die genoeg, ook bij deelvoldoening. Andere lezing: wie het papier houdt,
geeft altijd ook een losse kwijting (lid 2, "mits"). -/
@[artikel "6:49" 1, artikel "6:49" 2, artikel "6:49" 3]
def Papierkwijting.voldoende (p : Papierkwijting) : Bool :=
  ((!p.opPapierGeeist || p.opPapierKwijting) && (!p.afgifteGeeist || p.papierAfgegeven)) ||
    ((!p.geheelVoldaan || p.nodigVoorAndereRechten) && p.opPapierKwijting && p.losseKwijting) ||
    (p.losseKwijting && (!p.bewijsOfZekerheidVerlangd || p.vernietigdOfWaardeloosAangetoond ||
      p.zekerheidsjaren.any (art6_49_zekerheidsduur p.verwachteJaren)))

/-- Art. 6:49 lid 4: de schuldenaar kan opschorten "indien de schuldeiser niet aan de
vorige leden voldoet". Voor een vordering op naam geldt dit artikel niet. -/
@[artikel "6:49" 4]
def art6_49_magOpschorten (vorm : Vorderingsvorm) (p : Papierkwijting) : Bool :=
  vorm != .opNaam && !p.voldoende

/-- Bij deelbetaling van orderpapier moet de schuldenaar zonder afgifte nog steeds een
aparte kwijting krijgen naast die op het papier; na volledige betaling moet hij het papier
krijgen, tenzij de schuldeiser het nog nodig heeft. Op naam geldt dit alles niet. -/
theorem art6_49_orderpapier :
    let mag := art6_49_magOpschorten .aanOrder
    let deel : Papierkwijting := { geheelVoldaan := false, opPapierKwijting := true }
    mag deel = true ∧ mag { deel with losseKwijting := true } = false ∧
    mag { deel with opPapierKwijting := false, losseKwijting := true } = true ∧
    mag { opPapierKwijting := true, losseKwijting := true } = true ∧
    mag { opPapierKwijting := true, losseKwijting := true, nodigVoorAndereRechten := true } = false ∧
    mag { opPapierKwijting := true, papierAfgegeven := true } = false ∧ mag { papierAfgegeven := true } = true ∧
    art6_49_magOpschorten .aanToonder {} = true ∧ art6_49_magOpschorten .opNaam {} = false := by decide

/-- Een losse kwijting is genoeg als de schuldenaar geen bewijs of zekerheid verlangt.
Verlangt hij dat wel, dan helpt alleen aangetoond verlies of genoeg zekerheid: voor acht
jaren blootstelling is zeven jaar te kort, en meer dan twintig jaar hoeft nooit. -/
theorem art6_49_lid3_opVerlangen :
    let mag := art6_49_magOpschorten .aanOrder
    let los : Papierkwijting := { losseKwijting := true }
    mag { los with bewijsOfZekerheidVerlangd := false } = false ∧ mag los = true ∧
    mag { bewijsOfZekerheidVerlangd := false } = true ∧
    mag { los with vernietigdOfWaardeloosAangetoond := true } = false ∧
    mag { vernietigdOfWaardeloosAangetoond := true } = true ∧
    mag { los with verwachteJaren := 8, zekerheidsjaren := some 7 } = true ∧
    mag { los with verwachteJaren := 8, zekerheidsjaren := some 8 } = false ∧
    mag { los with verwachteJaren := 30, zekerheidsjaren := some 19 } = true ∧
    mag { los with verwachteJaren := 30, zekerheidsjaren := some 20 } = false := by decide

/-- Wie niets eist, kan niet opschorten omdat hij niets kreeg. Eist hij alleen een
kwijting op het papier, dan is die genoeg; hetzelfde geldt voor de afgifte. -/
theorem art6_49_lid1_eisen :
    let mag := art6_49_magOpschorten .aanOrder
    mag { opPapierGeeist := false, afgifteGeeist := false } = false ∧ mag {} = true ∧
    mag { afgifteGeeist := false } = true ∧ mag { afgifteGeeist := false, opPapierKwijting := true } = false ∧
    mag { opPapierGeeist := false } = true ∧ mag { opPapierGeeist := false, papierAfgegeven := true } = false := by decide

/-- Art. 6:50: twee aangrenzende kwitanties voor gelijksoortige termijnen geven
een vermoeden voor de eerdere termijnen. Een kwitantie van de hoofdsom geeft
vermoeden van betaling van de rente en kosten. -/
@[artikel "6:50" 1, artikel "6:50" 2]
def art6_50_vermoedens (gelijksoortig tweeAchtereen hoofdkwitantie : Bool) : Bool × Bool :=
  (gelijksoortig && tweeAchtereen, hoofdkwitantie)

/-- Art. 6:51 lid 1: de soort zekerheid: persoonlijk, zoals borgtocht, of zakelijk, zoals
pand of hypotheek. -/
@[artikel "6:51" 1]
inductive Zekerheidssoort where
  | persoonlijk | zakelijk
  deriving DecidableEq, Repr

/-- Art. 6:51 lid 1: waarom iemand zekerheid stelt. -/
@[artikel "6:51" 1]
inductive Zekerheidsgrond where
  /-- Uit de wet vloeit voort dat hij verplicht is zekerheid te stellen. -/
  | wettelijkePlicht
  /-- Uit de wet vloeit voort dat zekerheid voorwaarde is voor een rechtsgevolg. -/
  | wettelijkeVoorwaarde
  /-- Een rechtshandeling, die deze soorten toelaat. Lid 1 geeft dan geen keuze. -/
  | rechtshandeling (toegelaten : List Zekerheidssoort)
  deriving DecidableEq, Repr

/-- Art. 6:51 lid 1: mag hij deze soort zekerheid aanbieden? Bij zekerheid uit de wet heeft
"hij die daartoe overgaat, de keuze". Laat een bijzondere bepaling de rechter de soort vaststellen,
zoals art. 1:363, dan gaat die voor; dat staat hier niet. -/
@[artikel "6:51" 1]
def Zekerheidsgrond.magAanbieden : Zekerheidsgrond → Zekerheidssoort → Bool
  | .wettelijkePlicht, _ | .wettelijkeVoorwaarde, _ => true
  | .rechtshandeling toegelaten, soort => toegelaten.contains soort

/-- Art. 6:51 lid 2: de aangeboden zekerheid moet de vordering en zo nodig rente en
kosten behoorlijk dekken en gemakkelijk uitwinbaar zijn. -/
@[artikel "6:51" 2]
def art6_51_dekking (schuld renteEnKosten waarde : Nat) (grondVoorNevendekking gemakkelijkVerhaalbaar : Bool) : Bool :=
  gemakkelijkVerhaalbaar && decide (schuld + (if grondVoorNevendekking then renteEnKosten else 0) ≤ waarde)

/-- Art. 6:51 lid 3: de schuldenaar vult onvoldoende geworden zekerheid aan
of vervangt haar, tenzij de oorzaak aan de schuldeiser is toe te rekenen. -/
@[artikel "6:51" 3]
def art6_51_aanvullen (vroegerVoldoende nuVoldoende toegerekendAanSchuldeiser : Bool) : Bool :=
  vroegerVoldoende && !nuVoldoende && !toegerekendAanSchuldeiser

/-- Wie volgens de wet een opschorting kan afwenden door zekerheid te stellen (art. 6:55),
mag een borg aanbieden in plaats van een pand; de wederpartij kan dat niet weigeren als de
dekking genoeg is. Is een zakelijke zekerheid afgesproken, dan volstaat een borg niet. -/
theorem art6_51_lid1_borgOfPand (soort : Zekerheidssoort) :
    let naAanbod (g : Zekerheidsgrond) (s : Zekerheidssoort) (waarde : Nat) :=
      (Opschortingsgrond.algemeen true true).magOpschorten
        { zekerheidGesteld := g.magAanbieden s && art6_51_dekking 1000 50 waarde true true }
    naAanbod .wettelijkeVoorwaarde soort 1050 = false ∧ naAanbod .wettelijkeVoorwaarde soort 1049 = true ∧
    Zekerheidsgrond.wettelijkePlicht.magAanbieden soort = true ∧
    (Zekerheidsgrond.rechtshandeling [.zakelijk]).magAanbieden .persoonlijk = false ∧
    (Zekerheidsgrond.rechtshandeling [.zakelijk]).magAanbieden .zakelijk = true ∧
    art6_51_dekking 1000 50 1000 false true = true ∧ art6_51_dekking 1000 50 1050 true false = false := by
  cases soort <;> decide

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
