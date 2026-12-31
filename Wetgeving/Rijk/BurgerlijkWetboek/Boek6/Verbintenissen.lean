import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtsvorderingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schuldeisersverzuim
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verrekening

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

/-- Art. 6:5 lid 1–3: een natuurlijke verbintenis wordt afdwingbaar door een
overeenkomst. Een aanbod om niet van de schuldenaar geldt bij kennisname als
aanvaard zolang de schuldeiser het niet onverwijld afwijst. De schenkingsregels
gelden voor de omzettingsovereenkomst niet. De tweede uitkomst geeft aan of
een omzettingsovereenkomst tot stand kwam waarop die uitzondering werkt. -/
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
    art6_2_gedragNageleefd true false = false ∧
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

/-- Art. 6:11 lid 1–4: het op het moment van bijdragen beschikbare verweer gaat mee.
Een uit een latere handeling van de schuldeiser ontstaan persoonlijk verweer gaat
niet mee. Verjaring kan alleen als beide schuldenaren haar konden inroepen. -/
@[artikel "6:11" 1, artikel "6:11" 2, artikel "6:11" 3, artikel "6:11" 4]
def art6_11_verweer (afwijkendeOnderlingeRegel : Option Bool)
    (bijOntstaanBeschikbaar laterDoorHandelingMetOfJegensAangesprokene verjaring betalerKonVerjaringInroepen : Bool) : Bool :=
  afwijkendeOnderlingeRegel.getD
    (bijOntstaanBeschikbaar && !laterDoorHandelingMetOfJegensAangesprokene &&
      (!verjaring || betalerKonVerjaringInroepen))

/-- Een medeschuldenaar draagt hoogstens zijn eigen deel bij en draagt niets bij
aan persoonlijke kosten. Zijn beroep op verjaring strandt als de betaler geen
beroep kon doen volgens art. 3:322. -/
theorem art6_10_en_11_bijdrageEnVerweer (d : Dag) :
    art6_10_bijdrage 1000 300 200 1000 150 false = (200, 30) ∧
    art6_10_bijdrage 1000 300 200 1000 150 true = (200, 0) ∧
    art6_11_verweer none true false true (art3_322_afgewezen true false none d) = false ∧
    art6_11_verweer none true false true (art3_322_afgewezen true true none d) = true := by
  simp [art6_10_bijdrage, art6_11_verweer, art3_322_afgewezen]

/-- Art. 6:12: de rechten van de schuldeiser gaan over voor het boven het eigen deel
gedelgde bedrag, ten hoogste voor het deel dat de aangesproken derde of medeschuldenaar
intern aangaat. Bij een andere prestatie wordt haar geldwaarde gebruikt. -/
@[artikel "6:12" 1, artikel "6:12" 2]
def art6_12_subrogatie (waardeGedelgd eigenDeel deelDerdeOfMedeschuldenaar : Nat) : Nat :=
  min (waardeGedelgd - eigenDeel) deelDerdeOfMedeschuldenaar

/-- De subrogatie en bijdrage uit art. 6:10 strekken voor een medeschuldenaar
tot hetzelfde gedeelte van de gedelgde hoofdschuld. Zonder betaling boven het
eigen deel gaan geen rechten over. -/
theorem art6_12_zelfdeBovengrens (waarde eigen ander : Nat) (h : waarde ≤ eigen) :
    art6_12_subrogatie waarde eigen ander = (art6_10_bijdrage waarde eigen ander 0 0 true).1 ∧
    art6_12_subrogatie waarde eigen ander = 0 := by
  simp [art6_12_subrogatie, art6_10_bijdrage, Nat.sub_eq_zero_of_le h]

/-- Art. 6:13 lid 1–3: de onverhaalbare bijdrage slaat om over de andere
schuldenaren naar hun interne aandelen. Betaalde een schuldenaar zonder eigen
aandeel en biedt geen intern draagplichtige verhaal, dan gelden de externe
bedragen van de overige niet-draagplichtigen. De omgeslagen bijdragen zijn
zowel ten laste van hen als later verhaalbaar op de oorspronkelijke schuldenaar. -/
@[artikel "6:13" 1, artikel "6:13" 2, artikel "6:13" 3]
def art6_13_omslag (onverhaalbaar : Nat) (interneAandelen externeBedragen : List Nat)
    (betalerGeenEigenAandeel geenDraagplichtigeBiedtVerhaal : Bool) : List Nat :=
  evenredig onverhaalbaar
    (if betalerGeenEigenAandeel && geenDraagplichtigeBiedtVerhaal then externeBedragen else interneAandelen)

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
