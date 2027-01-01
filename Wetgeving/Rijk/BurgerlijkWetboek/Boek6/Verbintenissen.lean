import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtsvorderingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schuldeisersverzuim
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verrekening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten

/-!
# Burgerlijk Wetboek Boek 6: verbintenissen en hoofdelijke schuldenaren

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 6:1: een verbintenis vereist een grondslag die uit de wet voortvloeit.
Art. 6:3 lid 2 bepaalt welke feiten een natuurlijke verbintenis kunnen dragen. -/
@[artikel "6:1", artikel "6:3" 2]
inductive GrondslagVerbintenis where
  | volgtUitWet
  | afdwingbaarheidOntzegdDoorWetOfRechtshandeling
  | dringendeMorelePlicht (maatschappelijkAlsVoldoeningAanTeMerken : Bool)
  | geenGrondslag

/-- Art. 6:1 en 6:3: onderscheid tussen geen verbintenis, een natuurlijke
verbintenis en een rechtens afdwingbare verbintenis. -/
@[artikel "6:1", artikel "6:3" 1, artikel "6:3" 2]
inductive AfdwingbaarheidVerbintenis where
  | geen | natuurlijk | afdwingbaar
  deriving DecidableEq, Repr

/-- Art. 6:1 en 6:3: welke verbintenis uit de grondslag voortvloeit. -/
@[artikel "6:1", artikel "6:3" 1, artikel "6:3" 2]
def GrondslagVerbintenis.gevolg : GrondslagVerbintenis → AfdwingbaarheidVerbintenis
  | .volgtUitWet => .afdwingbaar
  | .afdwingbaarheidOntzegdDoorWetOfRechtshandeling | .dringendeMorelePlicht true => .natuurlijk
  | .dringendeMorelePlicht false | .geenGrondslag => .geen

/-- Art. 6:4: op een natuurlijke verbintenis is de regel van overeenkomstige toepassing
tenzij de wet of de strekking van die regel dit uitsluit. -/
@[artikel "6:4"]
def AfdwingbaarheidVerbintenis.regelGeldt (strekkingOfWetSluitUit : Bool) : AfdwingbaarheidVerbintenis → Bool
  | .afdwingbaar => true
  | .natuurlijk => !strekkingOfWetSluitUit
  | .geen => false

/-- Een afdwingbare verbintenis volgt altijd de regels voor verbintenissen; art. 6:4 maakt
alleen voor de natuurlijke een uitzondering. Zonder verbintenis gelden zij niet. -/
theorem art6_4_alleenNatuurlijk (uitgesloten : Bool) :
    AfdwingbaarheidVerbintenis.afdwingbaar.regelGeldt uitgesloten = true ∧
    AfdwingbaarheidVerbintenis.natuurlijk.regelGeldt uitgesloten = !uitgesloten ∧
    AfdwingbaarheidVerbintenis.geen.regelGeldt uitgesloten = false := ⟨rfl, rfl, rfl⟩

/-- Art. 6:5 lid 1–3: een natuurlijke verbintenis wordt afdwingbaar door een
overeenkomst. Een aanbod om niet van de schuldenaar geldt bij kennisname als
aanvaard zolang de schuldeiser het niet onverwijld afwijst. De tweede uitkomst
geeft aan of een omzettingsovereenkomst tot stand kwam; daarvoor gelden de
schenkingsregels niet (`art6_5_lid3_schenkingOfGift`). -/
@[artikel "6:5" 1, artikel "6:5" 2, artikel "6:5" 3]
def AfdwingbaarheidVerbintenis.naOmzettingsaanbod (v : AfdwingbaarheidVerbintenis)
    (overeenkomstGesloten aanbodVanSchuldenaarOmNiet terKennis onverwijldAfgewezen : Bool) :
    AfdwingbaarheidVerbintenis × Bool :=
  if v == .natuurlijk &&
      (overeenkomstGesloten || (aanbodVanSchuldenaarOmNiet && terKennis && !onverwijldAfgewezen)) then
    (.afdwingbaar, true)
  else (v, false)

/-- Een dringende morele plicht kan pas door aanvaarding van het omzettingsaanbod
afdwingbaar worden, en alleen als haar naleving maatschappelijk als voldoening geldt. -/
theorem art6_3_tot_5_morelePlicht :
    let v := (GrondslagVerbintenis.dringendeMorelePlicht true).gevolg
    v = .natuurlijk ∧ (GrondslagVerbintenis.dringendeMorelePlicht false).gevolg = .geen ∧
    v.regelGeldt true = false ∧ v.regelGeldt false = true ∧
    v.naOmzettingsaanbod false true false false = (.natuurlijk, false) ∧
    v.naOmzettingsaanbod false true true true = (.natuurlijk, false) ∧
    v.naOmzettingsaanbod false true true false = (.afdwingbaar, true) := by decide

/-- Art. 6:5 lid 3: gelden voor deze handeling de bepalingen over schenkingen, en die
over giften? Dat volgt uit art. 7:175 lid 1 en 7:186 lid 2, maar niet voor de
overeenkomst die een natuurlijke verbintenis omzet. `omgezet`: de tweede uitkomst
van `naOmzettingsaanbod`. -/
@[artikel "6:5" 3]
def art6_5_lid3_schenkingOfGift (handeling : Bevoordeling) (omgezet : Bool) : Bool × Bool :=
  (!omgezet && art7_175_schenking handeling, !omgezet && art7_186_gift handeling)

/-- Wie om niet belooft een dringende morele plicht na te komen, schenkt niet, ook al
wint de ander erbij. Dezelfde belofte zonder zo'n plicht is wel een schenking en,
eenmaal opeisbaar, een gift. Zwijgen geldt in beide gevallen als aanvaarding. -/
theorem art6_5_lid3_geenSchenking :
    let belofte : Bevoordeling := ⟨true, .geen, true, true⟩
    let omgezet (g : GrondslagVerbintenis) := (g.gevolg.naOmzettingsaanbod false true true false).2
    art6_5_lid3_schenkingOfGift belofte (omgezet (.dringendeMorelePlicht true)) = (false, false) ∧
    art6_5_lid3_schenkingOfGift belofte (omgezet .geenGrondslag) = (true, true) ∧
    art6_5_lid3_schenkingOfGift { belofte with ontvangenOfOpeisbaar := false } false = (true, false) ∧
    art7_175_lid2_aangenomen true true false false = omgezet (.dringendeMorelePlicht true) := by decide

/-- Art. 6:2 lid 1 en 6:8: schuldeiser en schuldenaar en hoofdelijke schuldenaren
onderling moeten zich naar de eisen van redelijkheid en billijkheid gedragen. -/
@[artikel "6:2" 1, artikel "6:8"]
def art6_2_gedragNageleefd (onderlingeVerhouding gedragRedelijkEnBillijk : Bool) : Bool :=
  !onderlingeVerhouding || gedragRedelijkEnBillijk

/-- Art. 6:2 lid 2 en 6:8: een regel tussen betrokkenen geldt voor zover toepassing in
de gegeven omstandigheden niet naar redelijkheid en billijkheid onaanvaardbaar is. -/
@[artikel "6:2" 2, artikel "6:8"]
def art6_2_regelGeldt (regelGeldt onderlingeVerhouding toepassingOnaanvaardbaar : Bool) : Bool :=
  regelGeldt && !(onderlingeVerhouding && toepassingOnaanvaardbaar)

/-- Bij hoofdelijke schuldenaren kan een gedragsplicht zijn geschonden terwijl een
tussen hen geldende regel in het geval wel toepasbaar blijft. -/
theorem art6_8_hoofdelijkeSchuldenaren :
    art6_2_gedragNageleefd true false = false ∧ art6_2_gedragNageleefd true true = true ∧
    art6_2_gedragNageleefd false false = true ∧
    art6_2_regelGeldt true true false = true ∧ art6_2_regelGeldt true true true = false := by decide

/-- Art. 6:6: verdeling van aansprakelijkheid tegenover de schuldeiser. Bij de
gelijke verdeling is de uitkomst een teller en noemer, zodat geen afronding optreedt. -/
@[artikel "6:6" 1, artikel "6:6" 2, artikel "6:6" 3]
inductive VerdelingAansprakelijkheid where
  | gelijk | ongelijk (bedragVanSchuldenaar : Nat) | hoofdelijk

/-- Art. 6:6 lid 1–3: zonder afwijking uit wet, gewoonte of rechtshandeling zijn
de schuldenaren voor gelijke delen verbonden. Ondeelbaarheid leidt tot hoofdelijkheid.
Een contractueel beding kan op de aansprakelijkheid van rechtsopvolgers doorwerken. -/
@[artikel "6:6" 1, artikel "6:6" 2, artikel "6:6" 3]
def art6_6_verdeling (ondeelbaar : Bool) (afwijkendeVerdeling verdelingRechtsopvolgers : Option VerdelingAansprakelijkheid)
    (bijRechtsopvolging : Bool) : VerdelingAansprakelijkheid :=
  if ondeelbaar then .hoofdelijk
  else if bijRechtsopvolging then verdelingRechtsopvolgers.getD (afwijkendeVerdeling.getD .gelijk)
  else afwijkendeVerdeling.getD .gelijk

/-- Art. 6:6 en 6:7 lid 1: welk deel bij een schuldenaar kan worden gevorderd.
Bij hoofdelijkheid kan het geheel bij ieder afzonderlijk worden gevorderd. -/
@[artikel "6:6", artikel "6:7" 1]
def VerdelingAansprakelijkheid.teVorderen (schuld aantalSchuldenaren : Nat) :
    VerdelingAansprakelijkheid → Nat × Nat
  | .gelijk => (schuld, max 1 aantalSchuldenaren)
  | .ongelijk bedrag => (bedrag, 1)
  | .hoofdelijk => (schuld, 1)

/-- Van één van drie schuldenaren kan de schuldeiser als regel één derde vragen.
Bij ondeelbaarheid of een toepasselijk beding van hoofdelijkheid is dat de hele schuld. -/
theorem art6_6_geheelOfDeel (schuld : Nat) :
    (art6_6_verdeling false none none false).teVorderen schuld 3 = (schuld, 3) ∧
    (art6_6_verdeling true none none false).teVorderen schuld 3 = (schuld, 1) ∧
    (art6_6_verdeling false none (some .hoofdelijk) true).teVorderen schuld 3 = (schuld, 1) ∧
    (art6_6_verdeling false none (some .hoofdelijk) false).teVorderen schuld 3 = (schuld, 3) := by
  simp [art6_6_verdeling, VerdelingAansprakelijkheid.teVorderen]

/-- Een enige schuldenaar is voor het geheel verbonden. Wie voor een ongelijk deel is
verbonden, kan voor dat hele deel worden aangesproken. -/
theorem art6_6_enigeOfOngelijk (schuld deel : Nat) :
    VerdelingAansprakelijkheid.gelijk.teVorderen schuld 1 = (schuld, 1) ∧
    (art6_6_verdeling false (some (.ongelijk deel)) none false).teVorderen schuld 3 = (deel, 1) := ⟨rfl, rfl⟩

/-- Art. 6:7 lid 2: wie tegenover de schuldeiser heeft voldaan, bevrijdt mede-
schuldenaren voor het voldane. Naast nakoming telt delging door inbetalinggeving
of verrekening mee. Bij toepassing van art. 6:60 kan de rechter anders bepalen. -/
@[artikel "6:7" 2]
def art6_7_restMedeschuld (schuld nakoming inbetalinggeving : Nat) (verrekening : Option (Tegenvordering × Nat))
    (rechterlijkeBevrijding uitzonderingMedeschuldenaren : Bool) : Nat :=
  let rest := schuld - nakoming - inbetalinggeving
  if rechterlijkeBevrijding && !uitzonderingMedeschuldenaren then 0
  else verrekening.elim rest fun (tegen, bedrag) => (art6_127_lid1_rest tegen true rest bedrag).1

/-- Een rechterlijke bevrijding tijdens schuldeisersverzuim werkt door voor
medeschuldenaren, tenzij de rechter hen heeft uitgezonderd. -/
theorem art6_7_lid2_bevrijding (s : Schuldeisersverzuim) (d : Dag) (h : s.op d = true) :
    let bevrijd := s.bevrijd d true true true
    art6_7_restMedeschuld 900 0 0 none bevrijd false = 0 ∧
    art6_7_restMedeschuld 900 0 0 none bevrijd true = 900 ∧
    art6_7_restMedeschuld 900 300 100 none false false = 500 := by
  simp [art6_7_restMedeschuld, Schuldeisersverzuim.bevrijd, h]

/-- Verrekent een hoofdelijke schuldenaar 400, dan is van de 900 ook voor de anderen nog
500 over. Was hij niet bevoegd te verrekenen, dan verandert er niets. -/
theorem art6_7_lid2_verrekening :
    let t : Tegenvordering := ⟨true, true, true, true, false⟩
    art6_7_restMedeschuld 900 0 0 (some (t, 400)) false false = 500 ∧
    art6_7_restMedeschuld 900 0 0 (some ({ t with afdwingbaar := false }, 400)) false false = 900 := by decide

/-- Art. 6:9 lid 1 en 2: afstand om niet kan een hoofdelijk schuldenaar namens de
medeschuldenaren aanvaarden voor zover de afstand hen omvat. Uitstel werkt voor
hen alleen door als de schuldeiser dat bedoelde. -/
@[artikel "6:9" 1, artikel "6:9" 2]
def art6_9_medeschuldenaar (afstandOmNiet afstandBetreftMede uitstel uitstelBedoeldVoorMede : Bool) : Bool × Bool :=
  (afstandOmNiet && afstandBetreftMede, uitstel && uitstelBedoeldVoorMede)

/-- Een hoofdelijke schuldenaar kan afstand ten behoeve van een medeschuldenaar
aanvaarden, ook als het later verleende uitstel voor hemzelf bedoeld is. -/
theorem art6_9_afstandEnUitstel :
    art6_9_medeschuldenaar true true true false = (true, false) ∧
    art6_9_medeschuldenaar true false true true = (false, true) := by decide

/-- Art. 6:10 lid 1–3: de bijdrage aan het betaalde meerdere is begrensd door het
eigen aandeel van de medeschuldenaar. Redelijke gemeenschappelijke kosten worden
evenredig omgeslagen, naar beneden afgerond in centen. -/
@[artikel "6:10" 1, artikel "6:10" 2, artikel "6:10" 3]
def art6_10_bijdrage (gedelgd eigenDeel deelMedeschuldenaar totaleSchuld redelijkeKosten : Nat)
    (kostenPersoonlijk : Bool) : Nat × Nat :=
  (min (gedelgd - eigenDeel) deelMedeschuldenaar,
    if kostenPersoonlijk then 0 else redelijkeKosten * deelMedeschuldenaar / totaleSchuld)

/-- Art. 6:11 lid 3 met art. 3:322: had deze schuldenaar de voltooiing van de verjaring
jegens de schuldeiser kunnen inroepen toen de verplichting tot bijdragen ontstond?
Beslissend is of hij het kon, niet of hij het deed. Het kan als zijn verjaring toen
was voltooid en hij er toen geen afstand van had gedaan. `laatsteDag`: de laatste dag
van de verjaringstermijn die tegenover hem loopt. -/
@[artikel "6:11" 3]
def art6_11_lid3_konVerjaringInroepen (laatsteDag afstandOp : Option Dag) (bijdrageOntstaan : Dag) : Bool :=
  laatsteDag.any fun laatste =>
    art3_322_afgewezen (isVerjaard (some laatste) bijdrageOntstaan) true
      (afstandOp.filter (· ≤ bijdrageOntstaan)) (laatste + 1)

/-- Art. 6:11 lid 1–4: het op het moment van bijdragen beschikbare verweer gaat mee.
Een uit een latere handeling van de schuldeiser ontstaan persoonlijk verweer gaat
niet mee. Verjaring kan alleen als beide schuldenaren haar konden inroepen
(`art6_11_lid3_konVerjaringInroepen`): de aangesprokene volgens `bijOntstaanBeschikbaar`,
de betaler volgens `betalerKonVerjaringInroepen`. -/
@[artikel "6:11" 1, artikel "6:11" 2, artikel "6:11" 3, artikel "6:11" 4]
def art6_11_verweer (afwijkendeOnderlingeRegel : Option Bool)
    (bijOntstaanBeschikbaar laterDoorHandelingMetOfJegensAangesprokene verjaring betalerKonVerjaringInroepen : Bool) : Bool :=
  afwijkendeOnderlingeRegel.getD
    (bijOntstaanBeschikbaar && !laterDoorHandelingMetOfJegensAangesprokene &&
      (!verjaring || betalerKonVerjaringInroepen))

/-- Een medeschuldenaar draagt hoogstens zijn eigen deel bij en draagt niets bij
aan persoonlijke kosten. -/
theorem art6_10_bijdrageEnKosten :
    art6_10_bijdrage 1000 300 200 1000 150 false = (200, 30) ∧
    art6_10_bijdrage 1000 300 900 1000 0 false = (700, 0) ∧
    art6_10_bijdrage 1000 300 200 1000 150 true = (200, 0) := by decide

/-- Wie een verjaarde schuld toch betaalt, kan de bijdrage niet halen bij een
medeschuldenaar voor wie zij ook verjaard was: de betaler had de verjaring kunnen
inroepen, ook al deed hij dat niet. Was zij voor een van beiden nog niet voltooid, of
had een van beiden er al afstand van gedaan, dan strandt het beroep. Afstand van na het
ontstaan van de bijdrageplicht verandert niets. -/
theorem art6_11_lid3_verjaring :
    let beroep (aangesprokene betaler : Option Dag × Option Dag) :=
      art6_11_verweer none (art6_11_lid3_konVerjaringInroepen aangesprokene.1 aangesprokene.2 20) false true
        (art6_11_lid3_konVerjaringInroepen betaler.1 betaler.2 20)
    beroep (some 10, none) (some 10, none) = true ∧
    beroep (some 10, none) (some 20, none) = false ∧ beroep (some 20, none) (some 10, none) = false ∧
    beroep (some 10, none) (some 19, none) = true ∧ beroep (some 10, none) (none, none) = false ∧
    beroep (some 10, none) (some 10, some 15) = false ∧ beroep (some 10, some 15) (some 10, none) = false ∧
    beroep (some 10, none) (some 10, some 11) = false ∧ beroep (some 10, none) (some 10, some 20) = false ∧ beroep (some 10, none) (some 10, some 21) = true ∧
    beroep (some 10, none) (some 10, some 5) = true := by decide

/-- Een ander verweer dan verjaring hangt niet af van wat de betaler kon. Een verweer
uit een latere handeling van de schuldeiser met de aangesprokene, zoals kwijtschelding,
gaat niet mee. De verhouding tussen de schuldenaren kan anders bepalen. -/
theorem art6_11_overigeVerweren (kon : Bool) :
    art6_11_verweer none true false false kon = true ∧ art6_11_verweer none true true false kon = false ∧
    art6_11_verweer none false false false kon = false ∧
    art6_11_verweer (some true) false true true false = true ∧
    art6_11_verweer (some false) true false false kon = false := by
  cases kon <;> decide

/-- Art. 6:12: de rechten van de schuldeiser gaan over voor het boven het eigen deel
gedelgde bedrag, ten hoogste voor het deel dat de aangesproken derde of medeschuldenaar
intern aangaat. Voor een andere prestatie dan geld: `art6_12_lid2_omgezet`. -/
@[artikel "6:12" 1]
def art6_12_subrogatie (waardeGedelgd eigenDeel deelDerdeOfMedeschuldenaar : Nat) : Nat :=
  min (waardeGedelgd - eigenDeel) deelDerdeOfMedeschuldenaar

/-- De subrogatie en bijdrage uit art. 6:10 strekken voor een medeschuldenaar
tot hetzelfde gedeelte van de gedelgde hoofdschuld, ook als meer dan het eigen deel
is gedelgd. Zonder betaling boven het eigen deel gaan geen rechten over. -/
theorem art6_12_zelfdeBovengrens (waarde eigen ander : Nat) :
    art6_12_subrogatie waarde eigen ander = (art6_10_bijdrage waarde eigen ander 0 0 true).1 ∧
    (waarde ≤ eigen → art6_12_subrogatie waarde eigen ander = 0) ∧
    art6_12_subrogatie 1000 300 200 = 200 ∧ art6_12_subrogatie 1000 300 900 = 700 := by
  refine ⟨rfl, fun h => ?_, by decide, by decide⟩
  simp [art6_12_subrogatie, Nat.sub_eq_zero_of_le h]

/-- Art. 6:12 lid 2: waarop de vordering is gericht: een geldsom, of een andere
prestatie met haar waarde in geld. -/
@[artikel "6:12" 2]
inductive Vorderingsinhoud where
  | geld (bedrag : Nat)
  | anders (waarde : Nat)
  deriving DecidableEq, Repr

/-- Art. 6:12 lid 2: de vordering die door de subrogatie overgaat. Betrof zij een andere
prestatie dan geld, dan wordt zij "omgezet in een geldvordering van gelijke waarde". -/
@[artikel "6:12" 2]
def art6_12_lid2_omgezet (gedelgd : Vorderingsinhoud) (eigenDeel deelDerdeOfMedeschuldenaar : Nat) : Vorderingsinhoud :=
  match gedelgd with
  | .geld waarde | .anders waarde => .geld (art6_12_subrogatie waarde eigenDeel deelDerdeOfMedeschuldenaar)

/-- Wie met een ander een auto van 10.000 moest leveren en dat alleen doet, kan van die
ander geen halve auto vragen maar wel 5.000. Dat is evenveel als bij een geldschuld van
gelijke waarde. -/
theorem art6_12_lid2_auto (waarde eigen ander : Nat) :
    art6_12_lid2_omgezet (.anders 10000) 5000 5000 = .geld 5000 ∧
    art6_12_lid2_omgezet (.anders waarde) eigen ander = art6_12_lid2_omgezet (.geld waarde) eigen ander :=
  ⟨by decide, rfl⟩

/-- Art. 6:13 lid 1 en 2: de onverhaalbare bijdrage slaat om over alle
medeschuldenaren van wie geen verhaal bood, ook over de betaler zelf, naar hun interne
aandelen. Betaalde een schuldenaar wie de schuld niet aanging en biedt geen intern
draagplichtige verhaal, dan gaat de omslag over alle schuldenaren wie de schuld niet
aanging, naar de bedragen waarvoor ieder bij de delging jegens de schuldeiser
aansprakelijk was. De betaler hoort dus in beide lijsten; wie geen verhaal bood in geen
van beide. Er wordt naar beneden afgerond op hele centen; de rest wordt niet omgeslagen. -/
@[artikel "6:13" 1, artikel "6:13" 2]
def art6_13_omslag (onverhaalbaar : Nat) (interneAandelen externeBedragen : List Nat)
    (betalerGeenEigenAandeel geenDraagplichtigeBiedtVerhaal : Bool) : List Nat :=
  evenredig onverhaalbaar
    (if betalerGeenEigenAandeel && geenDraagplichtigeBiedtVerhaal then externeBedragen else interneAandelen)

/-- Art. 6:13 lid 3: wat een in de omslag betrokkene nog kan terugvorderen van hem die
geen verhaal bood: wat hij in de omslag bijdroeg, voor zover hij het nog niet terugkreeg. -/
@[artikel "6:13" 3]
def art6_13_lid3_terugvordering (bijgedragen alTeruggekregen : Nat) : Nat := bijgedragen - alTeruggekregen

/-- Drie schuldenaren, onder wie de betaler, wie de schuld niet aanging en die ieder voor
het geheel aansprakelijk waren, delen het verlies: van 90 draagt ieder 30. Van 100
draagt ieder 33 en blijft er 1 cent over. Komt degene die geen verhaal bood weer aan
geld, dan vordert ieder zijn bijdrage terug, samen nooit meer dan het omgeslagen bedrag. -/
theorem art6_13_betalerDeeltMee (onverhaalbaar : Nat) (intern extern : List Nat) (a b : Bool) :
    art6_13_omslag 90 [] [90, 90, 90] true true = [30, 30, 30] ∧
    art6_13_omslag 100 [1, 1, 1] [] false false = [33, 33, 33] ∧
    (art6_13_omslag 60 [1, 2] [] false false).map (art6_13_lid3_terugvordering · 0) = [20, 40] ∧
    (art6_13_omslag 60 [1, 2] [] false false).map (art6_13_lid3_terugvordering · 15) = [5, 25] ∧
    ((art6_13_omslag onverhaalbaar intern extern a b).map (art6_13_lid3_terugvordering · 0)).sum ≤ onverhaalbaar := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have h : (art6_13_lid3_terugvordering · 0) = id := rfl
  rw [h, List.map_id]
  exact evenredig_nietMeer _ _

/-- Art. 6:14: afstand van de vordering raakt de bijdrage niet zonder toezegging
aan de medeschuldenaar die door de afstand zijn bijdrage zou verliezen. Bij die
toezegging gaat de bijdrage vervallen en vermindert de vordering met dat bedrag. -/
@[artikel "6:14"]
def art6_14_bijdrageNaAfstand (bijdrage vordering : Nat)
    (afstandJegensMedeschuldenaar toegezegdeVermindering : Bool) : Nat × Nat :=
  if afstandJegensMedeschuldenaar && toegezegdeVermindering then (0, vordering - bijdrage)
  else (bijdrage, vordering)

/-- Met verhaal op een draagplichtige geldt de gewone omslag. Is niemand met een
intern aandeel verhaalbaar, dan geldt voor de betaler zonder eigen aandeel de
omslag naar externe bedragen. Afstand in de verhouding tot de schuldeiser
bevrijdt een medeschuldenaar alleen na toezegging van vermindering. -/
theorem art6_13_en_14_draagplicht :
    art6_13_omslag 60 [1, 2] [1, 1] true false = [20, 40] ∧
    art6_13_omslag 60 [1, 2] [1, 1] false true = [20, 40] ∧
    art6_13_omslag 60 [1, 2] [1, 1] true true = [30, 30] ∧
    art6_14_bijdrageNaAfstand 30 200 true false = (30, 200) ∧
    art6_14_bijdrageNaAfstand 30 200 true true = (0, 170) := by decide

/-- **Wat bij de ene schuldenaar met een vonnis is geïnd, hoeft de andere niet meer te betalen** (art. 3:297 en 6:7 lid 2), net als bij een
vrijwillige betaling. Dat geldt tot het bedrag van de titel: met een vonnis voor 600 van een schuld van 1000 blijft er 400 over. -/
theorem art6_7_betalingUitTitel (schuld afgedwongen titel : Nat) : let rest (nagekomen : Nat) := art6_7_restMedeschuld schuld nagekomen 0 none false false
    rest (art3_297_nagekomen 0 afgedwongen titel) = schuld - min afgedwongen titel ∧ rest (art3_297_nagekomen 0 schuld schuld) = 0 ∧ rest (art3_297_nagekomen 0 schuld schuld) = rest (art3_297_nagekomen schuld 0 titel) ∧
    art6_7_restMedeschuld 1000 (art3_297_nagekomen 0 1000 600) 0 none false false = 400 := by
  simp [art6_7_restMedeschuld, art3_297_nagekomen]

end Wetgeving.BurgerlijkWetboek
