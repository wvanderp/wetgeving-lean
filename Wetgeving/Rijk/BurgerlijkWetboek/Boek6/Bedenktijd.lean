import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AanbodEnAanvaarding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Consumenteninformatie

/-!
# Burgerlijk Wetboek Boek 6: de bedenktijd van de consument (art. 6:230o–6:230s, 6:230t lid 3–5 en 6:230v lid 8)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

De wet spreekt van het recht van ontbinding zonder opgave van redenen. Of een termijn die in een weekend of op een feestdag afloopt nog een dag doorloopt, bepaalt Verordening (EEG, Euratom) nr. 1182/71 (art. 6:230i lid 2). Die verordening is nog niet
uitgewerkt; `verschuif` geeft de dag die zij aanwijst, en is standaard de dag zelf. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## Wanneer de termijn begint en eindigt (art. 6:230o) -/

/-- Hoe gekochte zaken binnenkomen bij de consument of een door hem aangewezen derde die niet de vervoerder is (art. 6:230o lid 1 onder b). -/
@[artikel "6:230o" 1]
inductive Zaaklevering where
  /-- 1° -/ | enkel (op : Dag)
  /-- 2°: meer zaken uit één bestelling, los geleverd. -/ | losseZaken (eerste laatste : Dag)
  /-- 3°: één zaak in delen of zendingen. -/ | inDelen (eerste laatste : Dag)
  /-- 4°: geregelde levering, zoals een abonnement. -/ | geregeld (eerste laatste : Dag)
  deriving DecidableEq, Repr

/-- De dag waarna de veertien dagen lopen. -/
@[artikel "6:230o" 1]
def Zaaklevering.beginpunt : Zaaklevering → Dag
  | .enkel d | .geregeld d _ => d
  | .losseZaken _ l | .inDelen _ l => l

/-- De feiten die de bedenktijd bepalen. Hoort er een `Consumentencontract` bij, dan telt de soort van dat contract. -/
@[artikel "6:230o" 1, artikel "6:230o" 2]
structure Bedenktijd where
  soort : Contractsoort
  gesloten : Dag
  levering : Option Zaaklevering := none
  /-- Lid 2: de dag waarop de informatie over het ontbindingsrecht (art. 6:230m lid 1 onder h) er volledig was; `none` zolang zij ontbreekt. -/
  volledigGeinformeerd : Option Dag
  deriving DecidableEq, Repr

/-- Art. 6:230o lid 1: het beginpunt; `none`: een koop die nog niet (helemaal) is geleverd. -/
@[artikel "6:230o" 1]
def Bedenktijd.beginpunt (b : Bedenktijd) : Option Dag := match b.soort with
  | .koop => b.levering.map (·.beginpunt)
  | _ => some b.gesloten

/-- Art. 6:230o lid 1 en 2: de laatste dag van de bedenktijd. Ontbrak de informatie, dan komt de tijd erbij tot zij is verstrekt, maar hoogstens twaalf maanden. `none`: de termijn is nog niet begonnen. -/
@[artikel "6:230o" 1, artikel "6:230o" 2, artikel "6:230i" 2]
def Bedenktijd.laatsteDag (b : Bedenktijd) (verschuif : Dag → Dag := id) : Option Dag := b.beginpunt.map fun d =>
  let uiterst := maandenLater d 12
  verschuif (max d (b.volledigGeinformeerd.elim uiterst (min uiterst)) + 14)

/-- **Veertien dagen vanaf de bezorging, en veertien dagen vanaf het tekenen bij een dienst.** Bij twee losse pakketten telt het laatste, bij een krantenabonnement de eerste krant. -/
theorem art6_230o_begin (g e l : Dag) (h : g ≤ e) (hl : g ≤ l) (h12 : g ≤ maandenLater e 12) (h12' : g ≤ maandenLater l 12) : (Bedenktijd.mk .koop g (some (.losseZaken e l)) (some g)).laatsteDag = some (l + 14) ∧
    (Bedenktijd.mk .koop g (some (.geregeld e l)) (some g)).laatsteDag = some (e + 14) ∧ (Bedenktijd.mk .koop g none (some g)).laatsteDag = none := by
  simp [Bedenktijd.laatsteDag, Bedenktijd.beginpunt, Zaaklevering.beginpunt, Nat.min_eq_right h12, Nat.min_eq_right h12', Nat.max_eq_left h, Nat.max_eq_left hl]

/-- **Verzwijgt de winkel de bedenktijd, dan duurt die een jaar en veertien dagen.** Levering op 1 maart 2026: tot en met 15 maart 2027. Vertelt hij het alsnog op 1 juni, dan tot en met 15 juni. -/
theorem art6_230o_lid2_verzwegen : let b (i : Option Dag) : Bedenktijd := ⟨.koop, Datum.nr ⟨2026, 2, 20⟩, some (.enkel (Datum.nr ⟨2026, 3, 1⟩)), i⟩
    (b none).laatsteDag = some (Datum.nr ⟨2027, 3, 15⟩) ∧ (b (some (Datum.nr ⟨2026, 6, 1⟩))).laatsteDag = some (Datum.nr ⟨2026, 6, 15⟩) ∧ (b (some (Datum.nr ⟨2026, 2, 20⟩))).laatsteDag = some (Datum.nr ⟨2026, 3, 15⟩) := by decide +kernel

/-- **Bij een keuken met montage begint de bedenktijd pas bij de levering, bij alleen montage al bij het tekenen** (art. 6:230g lid 2 en 6:230o lid 1). -/
theorem art6_230g_lid2_bedenktijd (g l : Dag) (i : Option Dag) : let start (metZaken : Bool) := (art6_230g_lid2_soort metZaken true).bind fun s => (Bedenktijd.mk s g (some (.enkel l)) i).beginpunt
    start true = some l ∧ start false = some g := ⟨rfl, rfl⟩

/-! ## Uitzonderingen (art. 6:230p) -/

/-- Contracten zonder bedenktijd (art. 6:230p). -/
@[artikel "6:230p"]
inductive GeenBedenktijd where
  /-- a: de prijs hangt af van schommelingen op de financiële markt binnen de termijn, waar de handelaar geen invloed op heeft. -/
  | marktprijs
  /-- b: de consument vroeg om een bezoek voor een dringende reparatie of onderhoud. `extra`: het gaat om iets waar hij niet uitdrukkelijk om vroeg, of om andere zaken dan voor de reparatie nodig. -/
  | dringendeReparatie (extra : Bool)
  /-- c -/ | openbareVeiling
  /-- d: een dienst die is nagekomen. Bij een betaalde dienst: met uitdrukkelijke instemming vooraf en verklaarde afstand. -/
  | dienstVoltooid (betaald instemmingVooraf afstandVerklaard : Bool)
  /-- e: accommodatie (niet om te wonen), goederenvervoer, autoverhuur, catering en vrije tijd. `vastTijdstip`: op een bepaald tijdstip of in een bepaalde periode. -/
  | vrijetijd (vastTijdstip : Bool)
  /-- f 1°: volgens specificaties of voor een bepaalde persoon gemaakt, niet geprefabriceerd. -/ | maatwerk
  /-- f 2° -/ | bederfelijk
  /-- f 3°: om hygiënische redenen verzegeld. -/ | hygiene (verzegelingVerbroken : Bool)
  /-- f 4°: onherroepelijk vermengd. -/ | vermengd
  /-- f 5°: alcohol met een levering pas na dertig dagen en een waarde die met de markt schommelt. -/ | wijnOpTermijn
  /-- f 6°: audio, video of software. -/ | beeldGeluidSoftware (verzegelingVerbroken : Bool)
  /-- f 7°: een krant of tijdschrift. -/ | losseKrant (abonnement : Bool)
  /-- g: digitale inhoud waarvan de levering is begonnen. Bij betaling: met uitdrukkelijke toestemming, verklaarde afstand en een bevestiging van de handelaar. -/
  | digitaalBegonnen (betaald toestemmingVooraf afstandVerklaard bevestigd : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:230p: vervalt het recht van ontbinding? -/
@[artikel "6:230p"]
def GeenBedenktijd.geldt : GeenBedenktijd → Bool
  | .marktprijs | .openbareVeiling | .maatwerk | .bederfelijk | .vermengd | .wijnOpTermijn => true
  | .dringendeReparatie extra => !extra
  | .dienstVoltooid b i a => !b || (i && a)
  | .vrijetijd v => v
  | .hygiene v | .beeldGeluidSoftware v => v
  | .losseKrant a => !a
  | .digitaalBegonnen b t a k => !b || (t && a && k)

/-- **Een hotelkamer voor een vaste datum kun je niet zomaar annuleren, een nieuwe broek wel; een film die je al kijkt alleen niet als de aanbieder het netjes heeft geregeld.** Vergeet hij de bevestiging, dan houdt de klant zijn recht. -/
theorem art6_230p_film : (GeenBedenktijd.vrijetijd true).geldt = true ∧ (GeenBedenktijd.digitaalBegonnen true true true false).geldt = false ∧ (GeenBedenktijd.digitaalBegonnen true true true true).geldt = true ∧ (GeenBedenktijd.hygiene false).geldt = false ∧
    (GeenBedenktijd.dringendeReparatie true).geldt = false := by decide

/-! ## Uitoefenen (art. 6:230o lid 3–5, 6:230oa en 6:230q) -/

/-- Hoe de consument ontbindt. -/
@[artikel "6:230o" 3, artikel "6:230o" 4, artikel "6:230oa" 5]
inductive Herroeping where
  /-- Het modelformulier, verzonden op deze dag. -/
  | modelformulier (verzonden : Dag)
  /-- Een andere verklaring aan de handelaar. -/
  | verklaring (gedaan : Dag) (ondubbelzinnig : Bool)
  /-- Art. 6:230oa: de functie op de site. -/
  | functie (ingediend : Dag)
  /-- Alleen terugsturen, zonder iets te zeggen. -/
  | zwijgendTeruggestuurd (op : Dag)
  deriving DecidableEq, Repr

/-- De dag waarop een geldige ontbinding is uitgebracht. -/
@[artikel "6:230o" 3, artikel "6:230oa" 5]
def Herroeping.op : Herroeping → Option Dag
  | .modelformulier d | .functie d => some d
  | .verklaring d o => if o then some d else none
  | .zwijgendTeruggestuurd _ => none

/-- Heeft de consument bij dit contract een recht van ontbinding? Alleen op afstand of buiten de verkoopruimte, en niet als een uitzondering van art. 6:230p geldt. Of het nog op tijd is, staat hier los van. -/
@[artikel "6:230o" 1, artikel "6:230p"]
def Consumentencontract.heeftOntbindingsrecht (c : Consumentencontract) (uitzonderingen : List GeenBedenktijd) : Bool :=
  c.regelGeldt ("o", 1) && (c.sluiting.opAfstand || c.sluiting.buitenVerkoopruimte) && !uitzonderingen.any (·.geldt)

/-- De laatste dag van de bedenktijd bij dit contract. De soort komt van het contract, niet van `b`. -/
@[artikel "6:230o" 1, artikel "6:230o" 2]
def Consumentencontract.laatsteBedenkdag (c : Consumentencontract) (b : Bedenktijd) (verschuif : Dag → Dag := id) : Option Dag := ({ b with soort := c.soort } : Bedenktijd).laatsteDag verschuif

/-- Is het contract op deze wijze op tijd ontbonden? De consument moet dat bewijzen (lid 5). Zolang de levering niet rond is, loopt de termijn nog niet en kan het ook. -/
@[artikel "6:230o" 1, artikel "6:230o" 3, artikel "6:230o" 5, artikel "6:230p"]
def Consumentencontract.ontbonden (c : Consumentencontract) (b : Bedenktijd) (uitzonderingen : List GeenBedenktijd) (h : Herroeping) (consumentBewijst : Bool := true) (verschuif : Dag → Dag := id) : Bool :=
  c.heeftOntbindingsrecht uitzonderingen && consumentBewijst && h.op.any fun d => (c.laatsteBedenkdag b verschuif).all (d ≤ ·)

/-- **Gekocht in de winkel is gekocht.** Bedenktijd is er alleen op afstand of buiten de verkoopruimte; ruilen in de winkel is beleefdheid. -/
theorem art6_230o_winkel (p : Consumentenprestatie) (b : Bedenktijd) (u : List GeenBedenktijd) (h : Herroeping) : ({ sluiting := { samenAanwezig := true, inVerkoopruimte := true }, prestatie := p } : Consumentencontract).ontbonden b u h = false := by
  simp [Consumentencontract.ontbonden, Consumentencontract.heeftOntbindingsrecht, Sluiting.opAfstand, Sluiting.buitenVerkoopruimte]

/-- **Op dag veertien mailen is op tijd, op dag vijftien niet, en alleen het pakket terugsturen telt niet.** -/
theorem art6_230o_dagVeertien : let c : Consumentencontract := { sluiting := { afstandssysteem := true, opAfstandGesloten := true }, prestatie := .prijs 5000 }
    let b : Bedenktijd := ⟨.koop, 100, some (.enkel 103), some 100⟩
    c.ontbonden b [] (.verklaring 117 true) = true ∧ c.ontbonden b [] (.verklaring 118 true) = false ∧ c.ontbonden b [] (.zwijgendTeruggestuurd 104) = false ∧ c.ontbonden b [] (.verklaring 101 true) = true ∧ c.ontbonden b [.maatwerk] (.functie 104) = false := by decide +kernel

/-- **Bij een dienst eindigt de bedenktijd veertien dagen na het tekenen, ook als iemand bij de dagen "koop" invulde**: het contract bepaalt de soort. -/
theorem art6_230o_soortVanContract : let c (s : Contractsoort) : Consumentencontract := { soort := s, sluiting := { afstandssysteem := true, opAfstandGesloten := true }, prestatie := .prijs 5000 }
    let b (s : Contractsoort) : Bedenktijd := ⟨s, 100, none, some 100⟩
    (c .dienst).ontbonden (b .koop) [] (.verklaring 500 true) = false ∧ (c .dienst).ontbonden (b .koop) [] (.verklaring 114 true) = true ∧ (c .koop).ontbonden (b .dienst) [] (.verklaring 500 true) = true := by decide +kernel

/-- De ontbindingsfunctie op een site of in een app (art. 6:230oa). -/
@[artikel "6:230oa" 1, artikel "6:230oa" 2, artikel "6:230oa" 3, artikel "6:230oa" 4, artikel "6:230oa" 5]
structure Ontbindingsfunctie where
  /-- Lid 1: duidelijk zichtbaar, gemakkelijk toegankelijk en ondubbelzinnig aangeduid. -/
  zichtbaarEnDuidelijk : Bool
  /-- Lid 2: de consument kan naam, contract en bevestigingsadres geven of bevestigen. -/
  gegevens : Bool
  /-- Lid 3: een aparte, duidelijk aangeduide functie om te bevestigen. -/
  bevestigknop : Bool
  /-- Lid 4: een onverwijlde ontvangstbevestiging op een duurzame drager, met inhoud, datum en tijd. -/
  ontvangstbevestiging : Bool
  /-- Lid 5: de hele termijn beschikbaar. -/
  steedsBeschikbaar : Bool
  deriving DecidableEq, Repr

/-- Art. 6:230oa lid 1–5: heeft de functie alles wat de wet vraagt? -/
@[artikel "6:230oa" 1, artikel "6:230oa" 2, artikel "6:230oa" 3, artikel "6:230oa" 4, artikel "6:230oa" 5]
def Ontbindingsfunctie.compleet (f : Ontbindingsfunctie) : Bool := f.zichtbaarEnDuidelijk && f.gegevens && f.bevestigknop && f.ontvangstbevestiging && f.steedsBeschikbaar

/-- Art. 6:230oa: moet de handelaar deze functie bieden, en doet hij dat goed? Zij hoort bij contracten op afstand die via een online-interface zijn gesloten, en alleen als de consument een recht van ontbinding heeft: de functie dient om "het recht van ontbinding" uit te
oefenen, en art. 6:230m lid 1 onder h noemt haar alleen "wanneer een recht van ontbinding van de overeenkomst bestaat". Voor financiële contracten: `art6_230w_lid2_functie`. -/
@[artikel "6:230oa" 1, artikel "6:230oa" 2, artikel "6:230oa" 3, artikel "6:230oa" 4, artikel "6:230oa" 5]
def art6_230oa_voldoet (c : Consumentencontract) (uitzonderingen : List GeenBedenktijd) (f : Option Ontbindingsfunctie) : Bool :=
  !(c.sluiting.opAfstand && c.sluiting.viaOnlineInterface && c.heeftOntbindingsrecht uitzonderingen) || f.any (·.compleet)

/-- Art. 6:230o lid 4: moet de handelaar de ontvangst onverwijld op een duurzame drager bevestigen? Bij elke elektronische ontbinding via zijn site, ook zonder de knop. -/
@[artikel "6:230o" 4]
def art6_230o_lid4_bevestigen (elektronischViaWebsite : Bool) : Bool := elektronischViaWebsite

/-- **Bestellen met één klik betekent ook opzeggen met een knop.** Wie telefonisch verkoopt, hoeft die knop niet te hebben, en een site die alleen hotelkamers voor een vaste datum verhuurt ook niet: daar valt niets te ontbinden. -/
theorem art6_230oa_knop (z g k o b : Bool) : let c (online : Bool) : Consumentencontract := { soort := .dienst, sluiting := { afstandssysteem := true, opAfstandGesloten := true, viaOnlineInterface := online }, prestatie := .prijs 10000 }
    art6_230oa_voldoet (c true) [] none = false ∧ art6_230oa_voldoet (c false) [] none = true ∧ art6_230oa_voldoet (c true) [.vrijetijd true] none = true ∧ art6_230oa_voldoet (c true) [.vrijetijd false] none = false ∧
    art6_230oa_voldoet (c true) [] (some ⟨z, g, k, o, b⟩) = (z && g && k && o && b) ∧ art6_230o_lid4_bevestigen true = true := by cases z <;> cases g <;> cases k <;> cases o <;> cases b <;> decide

/-- Art. 6:230q lid 1: kan de consument zijn aanbod herroepen? In afwijking van art. 6:219 ook als het onherroepelijk was, op de wijze en binnen de termijn van art. 6:230o. `gewoon`: de uitkomst volgens art. 6:219. -/
@[artikel "6:230q" 1]
def art6_230q_aanbodHerroepen (gewoon volgensArt230o : Bool) : Bool := gewoon || volgensArt230o

/-- Art. 6:230q lid 2: een aanvullende overeenkomst wordt van rechtswege mee ontbonden. Dat is er een over zaken of diensten in verband met het hoofdcontract, van de handelaar of van een derde met wie hij dat afsprak (art. 6:230g lid 1 onder q). -/
@[artikel "6:230q" 2, artikel "6:230g" 1]
def art6_230q_meeOntbonden (hoofdOntbonden inVerband vanHandelaar derdeMetAfspraak : Bool) : Bool := hoofdOntbonden && inVerband && (vanHandelaar || derdeMetAfspraak)

/-- **De telefoon terug betekent ook de verzekering terug**, tenzij de klant die op eigen houtje elders afsloot. Een aanbod met een vaste termijn is voor een consument toch niet onherroepelijk. -/
theorem art6_230q_verzekering : art6_230q_meeOntbonden true true false true = true ∧ art6_230q_meeOntbonden true true false false = false ∧ art6_219_onherroepelijk true false false = true ∧ art6_230q_aanbodHerroepen false true = true := by decide

/-! ## De handelaar betaalt terug (art. 6:230r) -/

/-- Wat er na de ontbinding is gebeurd. -/
@[artikel "6:230r" 1, artikel "6:230r" 3, artikel "6:230r" 4]
structure Retour where
  prijs : Nat
  /-- De gewone, goedkoopste standaardlevering. -/
  standaardlevering : Nat := 0
  /-- Lid 3: het meerdere omdat de consument uitdrukkelijk een duurdere levering koos. -/
  meerkostenSpoed : Nat := 0
  /-- De dag waarop de handelaar de verklaring ontving. -/
  verklaringOntvangen : Dag
  /-- Lid 4: de handelaar bood aan de zaken zelf op te halen. -/
  haaltZelfOp : Bool := false
  /-- Lid 4: de dag waarop de handelaar de zaken ontving, en de dag waarop de consument aantoonde dat hij ze terugstuurde. -/
  zakenOntvangen : Option Dag := none
  verzendingAangetoond : Option Dag := none
  /-- Er zijn zaken terug te geven. -/
  metZaken : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:230r lid 1 en 3: het bedrag dat terug moet: alles, ook de leveringskosten, maar niet het meerdere van een duurdere levering. -/
@[artikel "6:230r" 1, artikel "6:230r" 3]
def Retour.bedrag (r : Retour) : Nat := r.prijs + r.standaardlevering

/-- Art. 6:230r lid 1: de laatste dag om terug te betalen, veertien dagen na de ontvangst van de verklaring. -/
@[artikel "6:230r" 1]
def Retour.uiterlijk (r : Retour) (verschuif : Dag → Dag := id) : Dag := verschuif (r.verklaringOntvangen + 14)

/-- Art. 6:230r lid 4: vanaf wanneer kan de consument nakoming vorderen? Pas als de zaken er zijn of de verzending is aangetoond, wat het eerst komt. `none`: nog niet. -/
@[artikel "6:230r" 4]
def Retour.opeisbaarVanaf (r : Retour) (verschuif : Dag → Dag := id) : Option Dag :=
  if !r.metZaken || r.haaltZelfOp then some (r.uiterlijk verschuif + 1) else (eerste r.zakenOntvangen r.verzendingAangetoond).map (max (r.uiterlijk verschuif + 1))

/-- Art. 6:230r lid 2: mag de handelaar op deze wijze terugbetalen? Met hetzelfde betaalmiddel, of een ander waarmee de consument uitdrukkelijk instemde, en steeds zonder kosten voor hem. -/
@[artikel "6:230r" 2]
def art6_230r_lid2_betaalwijze (zelfdeBetaalmiddel uitdrukkelijkIngestemd kostenVoorConsument : Bool) : Bool := (zelfdeBetaalmiddel || uitdrukkelijkIngestemd) && !kostenVoorConsument

/-- **De verzendkosten krijg je terug, de toeslag voor spoed niet, en een tegoedbon hoef je niet te accepteren.** De winkel mag wachten tot het pakket er is of tot je het verzendbewijs stuurt. -/
theorem art6_230r_terug (p l s d a : Dag) (h : a ≤ d + 15) : let r : Retour := { prijs := p, standaardlevering := l, meerkostenSpoed := s, verklaringOntvangen := d }
    r.bedrag = p + l ∧ r.opeisbaarVanaf = none ∧ ({ r with verzendingAangetoond := some a } : Retour).opeisbaarVanaf = some (d + 15) ∧ art6_230r_lid2_betaalwijze false false false = false := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  simp [Retour.opeisbaarVanaf, Retour.uiterlijk, eerste]; exact Nat.max_eq_left h

/-- Inhoud die de consument zelf maakte of verstrekte, anders dan persoonsgegevens (art. 6:230r lid 5–7). -/
@[artikel "6:230r" 5, artikel "6:230r" 6]
inductive EigenInhoud where
  /-- a: heeft geen nut buiten de dienst. -/ | nutteloosErbuiten
  /-- b: gaat alleen over het gebruik van de dienst. -/ | gebruiksgegevens
  /-- c: samengevoegd en niet redelijk te ontvlechten. -/ | samengevoegd
  /-- d: samen met anderen gemaakt, die haar kunnen blijven gebruiken. -/ | gezamenlijk
  /-- Alle andere inhoud, zoals eigen foto's. -/ | gewoon
  deriving DecidableEq, Repr

/-- Art. 6:230r lid 5: mag de handelaar haar na de ontbinding blijven gebruiken? -/
@[artikel "6:230r" 5]
def EigenInhoud.magBlijvenGebruiken (i : EigenInhoud) : Bool := i != .gewoon

/-- Art. 6:230r lid 6: moet hij haar op verzoek kosteloos, binnen redelijke tijd en in een gangbaar formaat teruggeven? -/
@[artikel "6:230r" 6]
def EigenInhoud.teruggeven (i : EigenInhoud) (gevraagd : Bool) : Bool := gevraagd && (i == .gewoon || i == .gezamenlijk)

/-- Art. 6:230r lid 7 en 6:230s lid 7: na de ontbinding mag de handelaar het gebruik beletten, en moet de consument er zelf mee stoppen en het ook niet aan anderen geven. -/
@[artikel "6:230r" 7, artikel "6:230s" 7]
def art6_230s_lid7_magGebruiken (ontbonden : Bool) : Bool := !ontbonden

/-- **Je eigen foto's krijg je terug en de dienst mag ze niet houden; een gezamenlijk gemaakt document krijg je ook, maar dat mag blijven staan.** Persoonsgegevens volgen de AVG. -/
theorem art6_230r_fotos : (EigenInhoud.gewoon.teruggeven true, EigenInhoud.gewoon.magBlijvenGebruiken) = (true, false) ∧ (EigenInhoud.gezamenlijk.teruggeven true, EigenInhoud.gezamenlijk.magBlijvenGebruiken) = (true, true) ∧
    (EigenInhoud.gebruiksgegevens.teruggeven true, EigenInhoud.gebruiksgegevens.magBlijvenGebruiken) = (false, true) ∧ art6_230s_lid7_magGebruiken true = false := by decide

/-! ## De consument stuurt terug (art. 6:230s en 6:230t lid 3–5) -/

/-- Art. 6:230s lid 1: de laatste dag om de zaak terug te sturen of te overhandigen: veertien dagen na het uitbrengen van de verklaring. `none`: de handelaar haalt haar zelf op. -/
@[artikel "6:230s" 1]
def art6_230s_lid1_uiterlijk (verklaringUitgebracht : Dag) (handelaarHaaltOp : Bool) (verschuif : Dag → Dag := id) : Option Dag := if handelaarHaaltOp then none else some (verschuif (verklaringUitgebracht + 14))

/-- Art. 6:230t lid 4: moet de handelaar de zaak op zijn kosten ophalen? Als zij buiten de verkoopruimte is verkocht, bij het sluiten thuis is geleverd en niet met de gewone post terug kan. -/
@[artikel "6:230t" 4]
def art6_230t_lid4_ophalen (s : Sluiting) (thuisGeleverdBijSluiten nietPerPost : Bool) : Bool := s.buitenVerkoopruimte && thuisGeleverdBijSluiten && nietPerPost

/-- Hoe de consument met de zaak en de informatie omging. -/
@[artikel "6:230s" 2, artikel "6:230s" 3]
structure Retourkosten where
  verzendkosten : Nat
  /-- Lid 2: de handelaar vertelde dat de consument deze kosten draagt. -/
  verzendkostenGemeld : Bool
  waardevermindering : Nat := 0
  /-- Lid 3: hij ging verder dan nodig om aard, kenmerken en werking vast te stellen. -/
  verderDanNodig : Bool := false
  /-- Lid 3: hij was geïnformeerd over zijn ontbindingsrecht (art. 6:230m lid 1 onder h). -/
  overRechtGeinformeerd : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:230s lid 2, 3 en 6: wat het terugsturen de consument kost. Andere kosten of aansprakelijkheid zijn er niet (lid 6). Leeskeuze: lid 6 behoudt met zoveel woorden alleen lid 3 en art. 6:230r lid 3 voor,
maar lid 2 (terugzenden) en lid 4 (het geleverde deel) leggen de consument zelf een betaling op en gelden dus ook. Letterlijk gelezen zou lid 6 ze opheffen. -/
@[artikel "6:230s" 2, artikel "6:230s" 3, artikel "6:230s" 6]
def Retourkosten.voorConsument (r : Retourkosten) : Nat := (if r.verzendkostenGemeld then r.verzendkosten else 0) + (if r.verderDanNodig && r.overRechtGeinformeerd then r.waardevermindering else 0)

/-- **Een jas passen mag, een week dragen kost geld, tenzij de winkel de bedenktijd had verzwegen.** Zei de winkel niets over retourkosten, dan betaalt hij die zelf. -/
theorem art6_230s_jas (v w : Nat) : (Retourkosten.mk v true w false true).voorConsument = v ∧ (Retourkosten.mk v true w true true).voorConsument = v + w ∧ (Retourkosten.mk v true w true false).voorConsument = v ∧ (Retourkosten.mk v false w false true).voorConsument = 0 := by
  simp [Retourkosten.voorConsument]

/-- Een dienst, nutslevering of digitale inhoud die tijdens de bedenktijd al (deels) is geleverd. -/
@[artikel "6:230s" 4, artikel "6:230s" 5, artikel "6:230t" 3, artikel "6:230v" 8]
structure Vroegbegin where
  soort : Contractsoort
  /-- De totale prijs, en of die excessief is. -/
  totalePrijs : Nat
  excessief : Bool := false
  /-- Lid 4, laatste zin: "de marktwaarde van het gedeelte van de overeenkomst dat is uitgevoerd", dus niet van het geheel. Telt alleen bij een excessieve prijs. -/
  marktwaardeUitgevoerd : Nat := 0
  /-- Hoeveel van hoeveel delen was geleverd op het moment van de ontbinding. -/
  geleverd : Nat
  delen : Nat
  /-- De consument vroeg uitdrukkelijk om te beginnen, met de verklaring dat zijn recht vervalt als alles is nagekomen. Buiten de verkoopruimte schriftelijk op een duurzame drager. -/
  uitdrukkelijkVerzoek : Bool
  /-- De handelaar gaf de informatie van art. 6:230m lid 1 onder h en j. -/
  geinformeerd : Bool := true
  /-- Bij digitale inhoud: afstand verklaard en bevestigd (art. 6:230p onder g). -/
  afstandEnBevestiging : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:230t lid 3 en 6:230v lid 8: mag de handelaar al tijdens de bedenktijd beginnen met een betaalde dienst of nutslevering? Alleen op uitdrukkelijk verzoek; aan de deur moet dat op schrift (`opDuurzameDrager`). -/
@[artikel "6:230t" 3, artikel "6:230v" 8]
def art6_230t_lid3_magBeginnen (s : Sluiting) (uitdrukkelijkVerzoek afstandNaVoltooiing opDuurzameDrager : Bool) : Bool := uitdrukkelijkVerzoek && afstandNaVoltooiing && (!s.buitenVerkoopruimte || opDuurzameDrager)

/-- Art. 6:230s lid 4 en 5: wat de consument voor het geleverde deel betaalt. Bij een dienst of nutslevering een evenredig deel van de totale prijs, of bij een excessieve prijs de marktwaarde van wat is uitgevoerd, maar niets als de handelaar niet informeerde of zonder verzoek begon. Bij digitale inhoud niets, omdat het recht alleen
bestaat als aan art. 6:230p onder g niet is voldaan. -/
@[artikel "6:230s" 4, artikel "6:230s" 5]
def Vroegbegin.vergoeding (v : Vroegbegin) : Nat := match v.soort with
  | .digitaleInhoud => if v.uitdrukkelijkVerzoek && v.afstandEnBevestiging then v.totalePrijs * v.geleverd / v.delen else 0
  | _ => if v.uitdrukkelijkVerzoek && v.geinformeerd then (if v.excessief then v.marktwaardeUitgevoerd else v.totalePrijs * v.geleverd / v.delen) else 0

/-- **De schilder die op jouw verzoek meteen begon, krijgt zijn werk tot dat moment betaald; begon hij uit zichzelf, dan niets.** Eén van de vier muren voor € 400: € 100. Is die prijs excessief, dan telt wat die ene muur op de markt waard is, met het voorwerk erbij: € 80. -/
theorem art6_230s_schilder : let v : Vroegbegin := { soort := .dienst, totalePrijs := 40000, geleverd := 1, delen := 4, uitdrukkelijkVerzoek := true }
    v.vergoeding = 10000 ∧ ({ v with uitdrukkelijkVerzoek := false } : Vroegbegin).vergoeding = 0 ∧ ({ v with geinformeerd := false } : Vroegbegin).vergoeding = 0 ∧ ({ v with excessief := true, marktwaardeUitgevoerd := 8000 } : Vroegbegin).vergoeding = 8000 ∧
    art6_230t_lid3_magBeginnen { samenAanwezig := true } true true false = false ∧ art6_230t_lid3_magBeginnen { afstandssysteem := true, opAfstandGesloten := true } true true false = true := by decide

/-- **Een half gekeken film die je nog mag ontbinden, is gratis**: ontbreekt een van de drie eisen van art. 6:230p onder g, dan is er bedenktijd en geen vergoeding; zijn zij alle drie vervuld, dan is er geen bedenktijd. -/
theorem art6_230s_lid5_film (t a k : Bool) (p g n : Nat) (h : (GeenBedenktijd.digitaalBegonnen true t a k).geldt = false) : (Vroegbegin.mk .digitaleInhoud p false 0 g n t true (a && k)).vergoeding = 0 := by
  cases t <;> cases a <;> cases k <;> simp_all [GeenBedenktijd.geldt, Vroegbegin.vergoeding]

/-- Art. 6:230t lid 5: vanaf wanneer kan de handelaar bij een contract buiten de verkoopruimte betaling vorderen? Pas na de bedenktijd, behalve in "het in artikel 230s lid 4 bedoelde geval": de consument heeft
ontbonden nadat de handelaar op zijn verzoek was begonnen; dan gaat het om de vergoeding van dat lid. Beginnen op verzoek alleen is niet genoeg. Heeft de consument geen recht van ontbinding, zoals bij maatwerk, dan is er
geen ontbindingstermijn (art. 6:230g lid 1 onder s) en houdt lid 5 niets tegen. `none`: de termijn loopt nog niet. `vandaag`: lid 5 staat niet in de weg; wanneer er dan betaald moet worden, volgt uit het contract. -/
@[artikel "6:230t" 5]
def art6_230t_lid5_betalingVanaf (c : Consumentencontract) (b : Bedenktijd) (uitzonderingen : List GeenBedenktijd) (opVerzoekBegonnen ontbonden : Bool) (vandaag : Dag) (verschuif : Dag → Dag := id) : Option Dag :=
  if (opVerzoekBegonnen && ontbonden) || !(c.sluiting.buitenVerkoopruimte && c.heeftOntbindingsrecht uitzonderingen) then some vandaag else (c.laatsteBedenkdag b verschuif).map (· + 1)

/-- **Aan de deur hoef je niet meteen te betalen.** De verkoper moet de veertien dagen uitzitten, en een zware kast haalt hij zelf weer op. -/
theorem art6_230t_deur : art6_230t_lid5_betalingVanaf { soort := .dienst, sluiting := { samenAanwezig := true }, prestatie := .prijs 10000 } ⟨.dienst, 100, none, some 100⟩ [] false false 101 = some 115 ∧ art6_230t_lid4_ophalen { samenAanwezig := true } true true = true ∧ art6_230t_lid4_ophalen { afstandssysteem := true, opAfstandGesloten := true } true true = false ∧
    art6_230s_lid1_uiterlijk 110 true = none ∧ art6_230s_lid1_uiterlijk 110 false = some 124 := by
  refine ⟨by decide +kernel, by decide, by decide, rfl, rfl⟩

/-- **Gordijnen op maat kun je niet terugsturen, dus hoeft de verkoper op zijn geld niet te wachten.** Bij gewone gordijnen, verkocht op dag 100 en geleverd op dag 130, wel tot dag 145. Voor een webwinkel geldt lid 5 niet. -/
theorem art6_230t_lid5_maatwerk : let c (s : Sluiting) : Consumentencontract := { sluiting := s, prestatie := .prijs 50000 }; let deur : Sluiting := { samenAanwezig := true }; let b : Bedenktijd := ⟨.koop, 100, some (.enkel 130), some 100⟩
    art6_230t_lid5_betalingVanaf (c deur) b [.maatwerk] false false 131 = some 131 ∧ art6_230t_lid5_betalingVanaf (c deur) b [] false false 131 = some 145 ∧
    art6_230t_lid5_betalingVanaf (c deur) { b with levering := none } [] false false 131 = none ∧ art6_230t_lid5_betalingVanaf (c { afstandssysteem := true, opAfstandGesloten := true }) b [] false false 131 = some 131 := by decide +kernel

/-- **De schilder die op verzoek meteen begon, moet toch de bedenktijd uitzitten, tenzij de klant ontbindt**: dan kan hij de vergoeding voor het werk tot dan toe meteen vorderen (art. 6:230t lid 5 en 6:230s lid 4). Begon hij
uit zichzelf, dan geldt die uitzondering niet; na de ontbinding heeft hij dan ook later niets te vorderen (art. 6:230s lid 5 onder a 2°). -/
theorem art6_230t_lid5_schilder : let vanaf (opVerzoek ontbonden : Bool) := art6_230t_lid5_betalingVanaf { soort := .dienst, sluiting := { samenAanwezig := true }, prestatie := .prijs 40000 } ⟨.dienst, 100, none, some 100⟩ [] opVerzoek ontbonden 105
    vanaf true false = some 115 ∧ vanaf true true = some 105 ∧ vanaf false true = some 115 := by decide +kernel

/-- **Zonder bevestiging op papier houdt wie aan de deur een download kocht zijn bedenktijd**, ook als hij er afstand van deed (art. 6:230p onder g 3° en 6:230t lid 2). -/
theorem art6_230p_zonderBevestiging : let g (stuk : Option Contractstuk) (afstand : Bool) := (GeenBedenktijd.digitaalBegonnen true true true (art6_230t_lid2_voldoet .papier stuk (some afstand))).geldt
    g (some .bevestiging) true = true ∧ g (some .bevestiging) false = false ∧ g none true = false := by decide

/-! ## Grenzen -/

/-- **Een voltooide dienst is alleen definitief als de klant daar vooraf mee instemde én afstand deed**; een gratis dienst altijd. Een losse krant kan niet terug, een abonnement wel worden ontbonden. -/
theorem art6_230p_voltooid (i a : Bool) : ((GeenBedenktijd.dienstVoltooid true i a).geldt = true ↔ i = true ∧ a = true) ∧ (GeenBedenktijd.dienstVoltooid false i a).geldt = true ∧ (GeenBedenktijd.losseKrant false).geldt = true ∧ (GeenBedenktijd.losseKrant true).geldt = false := by cases i <;> cases a <;> decide

/-- **Terugbetalen gaat zonder kosten voor de klant, met zijn eigen betaalmiddel of een dat hij goedvond.** -/
theorem art6_230r_lid2_wijzen (k : Bool) : art6_230r_lid2_betaalwijze true false k = !k ∧ art6_230r_lid2_betaalwijze false true k = !k := by cases k <;> decide

/-- **Haalt de winkel de zaak zelf op, of is er niets terug te sturen, dan is het geld na veertien dagen opeisbaar.** -/
theorem art6_230r_zonderTerugsturen (p d : Nat) (h m : Bool) (hm : h = true ∨ m = false) : (Retour.mk p 0 0 d h none none m).opeisbaarVanaf = some (d + 15) := by
  rcases hm with rfl | rfl <;> simp [Retour.opeisbaarVanaf, Retour.uiterlijk]

end Wetgeving.BurgerlijkWetboek
