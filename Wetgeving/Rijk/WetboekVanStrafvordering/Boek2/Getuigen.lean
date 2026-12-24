import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.RechterCommissaris
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Toezegging

/-!
# Wetboek van Strafvordering, Boek 2, titel III: het verhoor van getuigen (art. 210–226f en 226m–226s)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 210: de rechter-commissaris hoort wie hij nodig vindt, wie de rechter beveelt of de officier vordert. De officier kan de dagvaarding
weigeren als hij anonimiteit heeft toegezegd; hij vordert dan meteen de status van bedreigde of afgeschermde getuige. -/
@[artikel "210" 1, artikel "210" 2, artikel "210" 3]
def art210_magWeigeren (anonimiteitToegezegd gedagvaardAlsAnoniem : Bool) : Bool := anonimiteitToegezegd && !gedagvaardAlsAnoniem

/-- Art. 213: wie is gedagvaard, moet komen; anders volgt een nieuwe dagvaarding, met een bevel tot medebrenging. -/
@[artikel "213" 1, artikel "213" 2]
def art213_medebrenging (gedagvaard verschenen : Bool) : Bool := gedagvaard && !verschenen

/-! ## Waarheid en eed (art. 215–216a) -/

/-- Wie onder ede kan worden gehoord. -/
@[artikel "215", artikel "216" 1]
structure Gehoorde where
  /-- Een deskundige verklaart "naar waarheid en zijn geweten"; een getuige "de gehele waarheid". -/
  deskundige : Bool := false
  leeftijd : Nat := 18
  /-- Art. 216a lid 2: door een stoornis, aandoening of handicap beseft hij de betekenis van de eed niet voldoende. -/
  beseftEedOnvoldoende : Bool := false
  /-- Art. 216 lid 1 onder a: waarschijnlijk niet op de zitting, of dat is te belastend. -/
  nietOpZitting : Bool := false
  /-- Art. 216 lid 1 onder b. -/
  nodigVoorUitlevering : Bool := false
  /-- Art. 216 lid 1 onder c: er is een rechtmatige afspraak (art. 226h lid 3 of 226k lid 1). -/
  afspraak : Bool := false
  /-- Art. 216 lid 2 en 3: de rechter-commissaris vindt het nodig. -/
  noodzakelijkGeacht : Bool := false
  deriving DecidableEq, Repr

/-- Hoe iemand belooft de waarheid te zeggen. -/
@[artikel "216a" 1, artikel "216a" 2, artikel "216a" 3]
inductive Waarheidsvorm where
  /-- Alleen de verklaring van art. 215. -/
  | verklaring
  | beedigd
  /-- Aangemaand in plaats van beëdigd. -/
  | aangemaand
  deriving DecidableEq, Repr

/-- Art. 215–216a: beëdigen, aanmanen of alleen laten verklaren? Onder de zestien nooit beëdigen. De reden staat in het proces-verbaal (art. 216a
lid 4). -/
@[artikel "215", artikel "216" 1, artikel "216" 2, artikel "216" 3, artikel "216a" 1, artikel "216a" 2, artikel "216a" 3, artikel "216a" 4]
def Gehoorde.vorm (g : Gehoorde) : Waarheidsvorm :=
  if g.nietOpZitting || g.nodigVoorUitlevering || g.afspraak || g.noodzakelijkGeacht then
    if !g.deskundige && (decide (g.leeftijd < 16) || g.beseftEedOnvoldoende) then .aangemaand else .beedigd
  else .verklaring

/-- **Een kind van vijftien staat nooit onder ede** bij de rechter-commissaris, en kan dus geen meineed plegen. -/
theorem art216a_kind (g : Gehoorde) (d : g.deskundige = false) (h : g.leeftijd < 16) : g.vorm ≠ .beedigd := by
  unfold Gehoorde.vorm
  split
  · simp [d, h]
  · decide

/-! ## Verschoning (art. 217–219b) -/

/-- De verwantschap van een getuige met de (mede)verdachte (art. 217). -/
@[artikel "217"]
inductive GetuigeVerwant where
  /-- 1°: bloed- of aanverwant in de rechte lijn, in elke graad. -/
  | rechteLijn
  /-- 2°: bloed- of aanverwant in de zijlijn, in deze graad. -/
  | zijlijn (graad : Nat)
  /-- 3°: (vroegere) echtgenoot of geregistreerde partner. -/
  | echtgenootOfPartner
  /-- Samenwonend, zonder huwelijk of registratie. -/
  | samenwoner
  | geen
  deriving DecidableEq, Repr

/-- Art. 217: mag deze verwant zwijgen? Zijlijn tot en met de derde graad. -/
@[artikel "217"]
def GetuigeVerwant.magZwijgen : GetuigeVerwant → Bool
  | .rechteLijn | .echtgenootOfPartner => true
  | .zijlijn graad => decide (graad ≤ 3)
  | .samenwoner | .geen => false

/-- **Wie jaren ongehuwd samenwoont met de verdachte moet getuigen, een gescheiden echtgenoot niet.** -/
theorem art217_samenwoner : GetuigeVerwant.samenwoner.magZwijgen = false ∧ GetuigeVerwant.echtgenootOfPartner.magZwijgen = true := by decide

/-- Art. 217 en 219 noemen de zijlijn verschillend: "tot den derden graad ingesloten" en "in den tweeden of derden graad". Een zijlijn begint bij de
tweede graad, dus de uitkomst is gelijk. -/
@[artikel "219"]
def art219_verwant : GetuigeVerwant → Bool
  | .rechteLijn | .echtgenootOfPartner => true
  | .zijlijn graad => decide (2 ≤ graad) && decide (graad ≤ 3)
  | .samenwoner | .geen => false

theorem art219_als217 (v : GetuigeVerwant) (h : ∀ g, v = .zijlijn g → 2 ≤ g) : art219_verwant v = v.magZwijgen := by
  cases v with
  | zijlijn g => simp [art219_verwant, GetuigeVerwant.magZwijgen, h g rfl]
  | _ => rfl

/-- Een beroep op een verschoningsrecht. -/
@[artikel "218", artikel "218a" 1, artikel "219", artikel "219a", artikel "219b"]
inductive Verschoningsberoep where
  /-- Art. 217. -/
  | verwant (v : GetuigeVerwant)
  /-- Art. 218: beroepsgeheim, alleen over wat hem als zodanig is toevertrouwd. -/
  | beroepsgeheim (toevertrouwd : Bool)
  /-- Art. 218a: journalist of publicist, over de herkomst van gegevens. `zwaarderBelang`: de rechter-commissaris wijst het beroep af omdat zwijgen een
  zwaarder maatschappelijk belang onevenredig schaadt. -/
  | bron (zwaarderBelang : Bool)
  /-- Art. 219: gevaar van strafrechtelijke veroordeling voor hemzelf of een verwant. -/
  | gevaarVeroordeling (zelf : Bool) (verwant : GetuigeVerwant)
  /-- Art. 219a: betrokken bij een verhoor met afscherming. -/
  | betrokkenBijAfscherming (noodzakelijk : Bool)
  /-- Art. 219b: betrokken bij een afgeschermde getuige: hij móét zwijgen. -/
  | afgeschermdeGetuige
  deriving DecidableEq, Repr

@[artikel "217", artikel "218", artikel "218a" 1, artikel "218a" 2, artikel "219", artikel "219a", artikel "219b"]
def Verschoningsberoep.slaagt : Verschoningsberoep → Bool
  | .verwant v => v.magZwijgen
  | .beroepsgeheim toevertrouwd => toevertrouwd
  | .bron zwaarderBelang => !zwaarderBelang
  | .gevaarVeroordeling zelf v => zelf || art219_verwant v
  | .betrokkenBijAfscherming noodzakelijk => noodzakelijk
  | .afgeschermdeGetuige => true

/-- Is zwijgen een plicht in plaats van een recht? -/
@[artikel "219b"]
def Verschoningsberoep.zwijgplicht (v : Verschoningsberoep) : Bool := v == .afgeschermdeGetuige

/-- Art. 220: geen schriftelijk opstel, wel aantekeningen als de rechter-commissaris dat om bijzondere redenen toestaat. -/
@[artikel "220" 1, artikel "220" 2]
def art220_aantekeningen (bijzondereRedenen toegestaan : Bool) : Bool := bijzondereRedenen && toegestaan

/-- Art. 226: Koning, vermoedelijke opvolger, hun echtgenoten en de Regent worden alleen met machtiging bij koninklijk besluit gehoord. -/
@[artikel "226" 1, artikel "226" 2]
def art226_horen (koninklijkePersoon machtigingKB : Bool) : Bool := !koninklijkePersoon || machtigingKB

/-! ## Gijzeling van een weigerachtige getuige (art. 221–225) -/

/-- De gijzeling van een getuige; tijden in minuten. -/
@[artikel "221", artikel "222"]
structure Getuigengijzeling where
  /-- Art. 221 lid 1: hij weigert zonder wettige grond. -/
  weigertZonderGrond : Bool
  dringendNoodzakelijk : Bool
  /-- Art. 221 lid 2: tijd tot het verslag aan de rechtbank. -/
  totVerslag : Nat
  /-- Art. 221 lid 2: tijd tussen verslag en beslissing van de rechtbank. -/
  totBeslissing : Nat
  /-- Art. 222: de bevelen van de rechtbank, in dagen. -/
  bevelen : List Nat
  deriving DecidableEq, Repr

/-- Art. 221 en 222: is de gijzeling toegestaan? Verslag binnen vierentwintig uur, beslissing binnen twee keer vierentwintig uur daarna, en bevelen van
hoogstens twaalf dagen. -/
@[artikel "221" 1, artikel "221" 2, artikel "222" 1, artikel "222" 2]
def Getuigengijzeling.toegestaan (g : Getuigengijzeling) : Bool :=
  g.weigertZonderGrond && g.dringendNoodzakelijk && decide (g.totVerslag ≤ etmaal 1) && decide (g.totBeslissing ≤ etmaal 2) &&
    g.bevelen.all (fun d => decide (d ≤ 12))

/-- Vóór de rechtbank beslist, zit een getuige hoogstens drie dagen vast. -/
theorem art221_drieDagen (g : Getuigengijzeling) (h : g.toegestaan = true) : g.totVerslag + g.totBeslissing ≤ etmaal 3 := by
  simp only [Getuigengijzeling.toegestaan, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : g.totVerslag ≤ 1440 := h.1.1.2
  have h2 : g.totBeslissing ≤ 2880 := h.1.2
  have e : etmaal 3 = 4320 := rfl
  omega

/-- **Gijzeling van een getuige kent geen maximum.** De rechtbank kan telkens met twaalf dagen verlengen; de wet zegt niet hoe vaak. Zij eindigt pas als
de getuige spreekt, niet meer nodig is, of het onderzoek is beëindigd (art. 223). Een verdachte kan vóór de zitting hoogstens honderdtien dagen
vastzitten. -/
theorem art222_geenMaximum (n : Nat) : ∃ g : Getuigengijzeling, g.toegestaan = true ∧ n ≤ g.bevelen.sum := by
  refine ⟨{ weigertZonderGrond := true, dringendNoodzakelijk := true, totVerslag := 0, totBeslissing := 0, bevelen := List.replicate n 12 }, ?_, ?_⟩
  · simp [Getuigengijzeling.toegestaan]
  · rw [List.sum_replicate_nat]; omega

/-- Art. 222 lid 3 en 224: de rechtbank kan de beroepsgroep horen; beschikkingen worden binnen vierentwintig uur betekend. -/
@[artikel "222" 3, artikel "224"]
def art224_betekendOpTijd (minuten : Nat) : Bool := decide (minuten ≤ etmaal 1)

/-- Waarom de gijzeling eindigt (art. 223 lid 1, 2 en 4). -/
@[artikel "223" 1, artikel "223" 2, artikel "223" 4]
def art223_ontslag (voldaan nietMeerNodig rechtbankBeveelt onderzoekBeeindigd : Bool) : Bool :=
  voldaan || nietMeerNodig || rechtbankBeveelt || onderzoekBeeindigd

/-- Art. 223 lid 3: na afwijzing van een verzoek om ontslag: drie dagen voor hoger beroep, en daarna drie dagen voor cassatie. -/
@[artikel "223" 3]
def art223_rechtsmiddelTot (betekening : Dag) : Dag := uitersteDag betekening 3

/-- Art. 225: de gegijzelde getuige kan vrij een advocaat spreken en schrijven; die mag de verhoren van de getuige lezen, en andere stukken als het
onderzoek het toelaat. -/
@[artikel "225" 1, artikel "225" 2, artikel "225" 3, artikel "225" 4]
def art225_inzage (verhoorVanGetuige onderzoekVerbiedt toegestaan : Bool) : Bool := verhoorVanGetuige || (!onderzoekVerbiedt && toegestaan)

/-! ## Bedreigde getuigen (art. 226a–226f) -/

/-- Een verzoek om de identiteit te verbergen (art. 226a). -/
@[artikel "226a" 1]
structure Bedreiging where
  /-- a: gegronde vrees voor leven, gezondheid, veiligheid, gezinsleven of sociaal-economisch bestaan van hem of een ander. -/
  gegrondeVrees : Bool
  /-- b: hij wil daarom niet verklaren. -/
  wilNietVerklaren : Bool
  deriving DecidableEq, Repr

/-- Art. 226a lid 1 en 2: is hij een bedreigde getuige? Partijen en getuige worden gehoord; de getuige krijgt een advocaat. -/
@[artikel "226a" 1, artikel "226a" 2]
def Bedreiging.bedreigdeGetuige (b : Bedreiging) : Bool := b.gegrondeVrees && b.wilNietVerklaren

/-- Wie ondanks de dreiging wil verklaren, krijgt geen anonimiteit. -/
theorem art226a_moedig (v : Bool) : ({ gegrondeVrees := v, wilNietVerklaren := false } : Bedreiging).bedreigdeGetuige = false := by
  cases v <;> rfl

/-- Art. 226a lid 3: wachten met het verhoor zolang beroep openstaat of loopt, tenzij het geen uitstel duldt; dan blijft het proces-verbaal bij de
rechter-commissaris. -/
@[artikel "226a" 3]
def art226a_verhoorNu (beroepOpenOfAanhangig geenUitstel : Bool) : Bool := !beroepOpenOfAanhangig || geenUitstel

/-- Art. 226b lid 1–4: de laatste dag voor hoger beroep: de officier veertien dagen na dagtekening, verdachte en getuige veertien dagen na betekening.
Geen cassatie. Wordt het beroep gegrond geoordeeld, dan wordt een al afgenomen verhoor vernietigd (lid 3). -/
@[artikel "226b" 1, artikel "226b" 2, artikel "226b" 3, artikel "226b" 4]
def art226b_beroepTot (dagtekening betekening : Dag) (doorOfficier : Bool) : Dag :=
  uitersteDag (if doorOfficier then dagtekening else betekening) 14

/-- Art. 226b lid 5: de rechters die onherroepelijk beslisten dat hij een bedreigde getuige is, zitten niet in de zittingscombinatie, op straffe van
nietigheid. -/
@[artikel "226b" 5]
def art226b_zittingGeldig (rechterBesliteOverStatus : Bool) : Bool := !rechterBesliteOverStatus

/-- Art. 226c–226f: wat de rechter-commissaris doet bij het verhoor: identiteit kennen en dat vermelden, beëdigen of aanmanen, verborgen houden,
betrouwbaarheid onderzoeken en verantwoorden. -/
@[artikel "226c" 1, artikel "226c" 2, artikel "226c" 3, artikel "226e", artikel "226f" 1, artikel "226f" 2, artikel "226f" 3]
structure AnoniemVerhoor where
  identiteitBekendBijRC : Bool
  beedigdOfAangemaand : Bool
  identiteitVerborgen : Bool
  betrouwbaarheidVerantwoord : Bool
  deriving DecidableEq, Repr

@[artikel "226c" 1, artikel "226c" 2, artikel "226c" 3, artikel "226e", artikel "226n" 1, artikel "226n" 2, artikel "226n" 3, artikel "226q"]
def AnoniemVerhoor.inOrde (v : AnoniemVerhoor) : Bool :=
  v.identiteitBekendBijRC && v.beedigdOfAangemaand && v.identiteitVerborgen && v.betrouwbaarheidVerantwoord

/-- Art. 226d: worden verdachte en raadsman beiden geweerd, dan ook de officier. Wordt alleen de verdachte geweerd, dan mag de officier blijven. De
afwezigen horen de inhoud en mogen vragen opgeven. -/
@[artikel "226d" 1, artikel "226d" 2, artikel "226d" 3, artikel "226p" 1, artikel "226p" 4, artikel "226p" 5]
def art226d_officierAanwezig (verdachteGeweerd raadsmanGeweerd : Bool) : Bool := !(verdachteGeweerd && raadsmanGeweerd)

/-! ## Afgeschermde getuigen (art. 226m–226s) -/

/-- Een afgeschermde getuige (art. 226m en 226n). -/
@[artikel "226m" 1, artikel "226n" 1]
structure Afscherming where
  /-- Art. 226m lid 1: de staatsveiligheid eist het. -/
  staatsveiligheid : Bool
  /-- Art. 226n lid 1: een zwaarwegend belang van de getuige of een ander. -/
  zwaarwegendBelangPersoon : Bool := false
  /-- Art. 226p lid 3: de getuige stemt in met verstrekking van het proces-verbaal. -/
  instemming : Bool
  deriving DecidableEq, Repr

/-- Art. 226m lid 1–3 en 226o: afgeschermd horen kan alleen voor de staatsveiligheid; de redenen staan in het proces-verbaal. -/
@[artikel "226m" 1, artikel "226m" 2, artikel "226m" 3, artikel "226o"]
def Afscherming.afgeschermd (a : Afscherming) : Bool := a.staatsveiligheid

/-- Art. 226n lid 1 en 226r: zijn identiteit verbergen kan ook voor een zwaarwegend belang van de getuige of een ander. -/
@[artikel "226n" 1, artikel "226r" 1, artikel "226r" 2]
def Afscherming.identiteitVerbergen (a : Afscherming) : Bool := a.afgeschermd && (a.zwaarwegendBelangPersoon || a.staatsveiligheid)

/-- Wat er met het verslag gebeurt. -/
inductive Verslaglot where
  | naarPartijenEnDossier
  /-- Onverwijld vernietigd, met een proces-verbaal daarvan. -/
  | vernietigd
  deriving DecidableEq, Repr

/-- Art. 226p lid 2–3 en 226s: met instemming naar partijen en in het dossier; zonder instemming wordt alles vernietigd. Instemming onthouden mag alleen
voor de staatsveiligheid. -/
@[artikel "226p" 2, artikel "226p" 3, artikel "226s" 1, artikel "226s" 2]
def Afscherming.verslag (a : Afscherming) : Verslaglot := if a.instemming || !a.staatsveiligheid then .naarPartijenEnDossier else .vernietigd

/-- **De getuige beslist zelf of zijn verklaring bestaat.** Bij een afgeschermde getuige is de staatsveiligheid per definitie in het spel (art. 226m),
zodat zijn weigering altijd tot vernietiging leidt, ook van een ontlastende verklaring. Beroep staat niet open (art. 226m lid 4). -/
@[artikel "226m" 4]
theorem art226p_weigering (a : Afscherming) (h : a.afgeschermd = true) (i : a.instemming = false) : a.verslag = .vernietigd := by
  have h' : a.staatsveiligheid = true := h
  simp [Afscherming.verslag, h', i]

end Wetgeving.WetboekVanStrafvordering
