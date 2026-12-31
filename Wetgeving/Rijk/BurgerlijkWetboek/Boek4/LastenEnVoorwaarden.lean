import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Begunstigden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Erfopvolging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Legaten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.VormUitersteWil
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.VoorwaardenEnKeuze

/-!
# Burgerlijk Wetboek Boek 4, titel 5, afdeling 3–5: lasten, stichtingen, tijdsbepaling en voorwaarde (art. 4:131–4:141)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Wat een testamentaire last is (art. 4:130) staat in `Erfopvolging.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## De testamentaire last (art. 4:131–4:134) -/

/-- Art. 4:131 lid 1: houdt een belaste erfgenaam of legataris zijn recht? Een ontbindende voorwaarde (art. 3:38): tot de dag waarop de rechter het vervallen verklaart wegens niet-uitvoering. -/
@[artikel "4:131" 1]
def art4_131_houdtRecht (vervallenVerklaard : Option Dag) (op : Dag) : Bool := Voorwaarde.ontbindend.werkt vervallenVerklaard op

/-- Wie om vervallenverklaring vraagt (art. 4:131 lid 2). -/
@[artikel "4:131" 2]
def art4_131_vervallenverklaring (lastNietUitgevoerd onmiddellijkBelanghebbend verzoek : Bool) : Bool := lastNietUitgevoerd && onmiddellijkBelanghebbend && verzoek

/-- **"Verzorg mijn kat" is niet af te dwingen, maar wie het niet doet kan de erfenis kwijtraken**, als iemand die er direct belang bij heeft dat vraagt. Tot de uitspraak blijft hij erfgenaam. -/
theorem art4_131_kat (d op : Dag) (h : op < d) : art4_117_legaat .verplichting = false ∧ art4_131_houdtRecht (some d) op = true ∧ art4_131_houdtRecht (some d) d = false ∧
    art4_131_vervallenverklaring true false true = false ∧ art4_131_vervallenverklaring true true true = true := by
  refine ⟨by decide, ?_, ?_, by decide, by decide⟩
  · simp [art4_131_houdtRecht, Voorwaarde.werkt, Nat.not_le.2 h]
  · simp [art4_131_houdtRecht, Voorwaarde.werkt]

/-- Art. 4:131 lid 3: blijft hij na de vervallenverklaring aansprakelijk tegenover schuldeisers en legatarissen, en kan hij het verhalen op wie zijn deel kreeg? Alleen wie met zijn hele vermogen aansprakelijk was. -/
@[artikel "4:131" 3]
def art4_131_blijftAansprakelijk (wasGeheelAansprakelijk : Bool) (schuld : Nat) : Nat × Nat := if wasGeheelAansprakelijk then (schuld, schuld) else (0, 0)

/-- **Je erfenis verliezen bevrijdt je niet van de schulden** als je zuiver had aanvaard; wat je betaalt, haal je terug. -/
theorem art4_131_schulden (s : Nat) : art4_131_blijftAansprakelijk true s = (s, s) ∧ art4_131_blijftAansprakelijk false s = (0, 0) := ⟨rfl, rfl⟩

/-- Art. 4:132: valt de belaste weg, dan gaat de last over op dezelfden als een legaat (art. 4:118). Anders dan daar zegt de wet niet dat zij kunnen volstaan met wat zij genieten; daarvoor is art. 4:134 lid 1 onder c. -/
@[artikel "4:132"]
def art4_132_opvolger (w : WeggevallenBelaste) (testamentAnders aardVerzet : Bool) : Option Opvolgerbelaste := w.opvolger testamentAnders aardVerzet

/-- Wie een voorwaarde naar zijn hand zet (art. 4:133 en 4:139). -/
@[artikel "4:133" 1, artikel "4:133" 2, artikel "4:139" 1, artikel "4:139" 2]
structure Voorwaardeingreep where
  soort : Voorwaarde
  /-- De vervulling is belet (`true`) of juist teweeggebracht (`false`). -/
  belet : Bool
  /-- Door wie daar volgens het artikel geen baat bij mag hebben. -/
  doorBelanghebbende : Bool
  redelijkheidVerlangtHet : Bool
  deriving DecidableEq, Repr

/-- Art. 4:133: geldt de voorwaarde van een last nu als vervuld? `none`: er verandert niets. Alleen beletten van een opschortende en teweegbrengen van een ontbindende voorwaarde worden gecorrigeerd. -/
@[artikel "4:133" 1, artikel "4:133" 2]
def Voorwaardeingreep.bijLast (v : Voorwaardeingreep) : Option Bool :=
  if !v.doorBelanghebbende || !v.redelijkheidVerlangtHet then none
  else match v.soort, v.belet with
    | .opschortend, true => some true
    | .ontbindend, false => some false
    | _, _ => none

/-- Art. 4:139: hetzelfde bij een erfstelling, waar het voor beide soorten voorwaarden geldt: beletten door wie het nu heeft maakt vervuld, teweegbrengen door wie het dan krijgt maakt niet vervuld. -/
@[artikel "4:139" 1, artikel "4:139" 2]
def Voorwaardeingreep.bijErfstelling (v : Voorwaardeingreep) : Option Bool := if v.doorBelanghebbende && v.redelijkheidVerlangtHet then some v.belet else none

/-- **Wie de voorwaarde saboteert, heeft er niets aan.** Waar de regel voor lasten ingrijpt, doet die voor erfstellingen hetzelfde. -/
theorem art4_139_sabotage (v : Voorwaardeingreep) (b : Bool) (h : v.bijLast = some b) : v.bijErfstelling = some b := by
  obtain ⟨s, be, d, r⟩ := v
  cases s <;> cases be <;> cases d <;> cases r <;> simp_all [Voorwaardeingreep.bijLast, Voorwaardeingreep.bijErfstelling]

/-- Voor een belette voorwaarde komt dit op hetzelfde neer als bij een gewone verbintenis (art. 6:23 lid 1). -/
theorem art4_139_als6_23 (d : Dag) (r : Bool) : (Voorwaardeingreep.mk .opschortend true true r).bijErfstelling = (art6_23_vervulling none (some d) false r).map fun _ => true := by cases r <;> rfl

/-- Waarom de rechter een last wijzigt of opheft (art. 4:134 lid 1). -/
@[artikel "4:134" 1]
inductive Lastwijzigingsgrond where
  /-- a: omstandigheden van na het overlijden, waardoor ongewijzigd laten om de betrokken belangen ongerechtvaardigd zou zijn. -/
  | gewijzigdeOmstandigheden (naOverlijden ongerechtvaardigd : Bool)
  /-- b: door inkorting of vermindering bezwaarlijk of onmogelijk uitvoerbaar. -/
  | doorInkorting
  /-- c: de last kwam door art. 4:132 op een ander te rusten. -/
  | overgegaan
  deriving DecidableEq, Repr

/-- Wie het verzoekt. -/
@[artikel "4:134" 1]
inductive Lastverzoeker where
  | belaste
  | openbaarMinisterie
  /-- Bijvoorbeeld wie van de last voordeel heeft. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:134: kan de rechter de last wijzigen? Hij houdt zoveel mogelijk rekening met de bedoeling van de erflater (lid 2). `voorEigenRekening`: lid 3 met art. 6:258 lid 2. -/
@[artikel "4:134" 1, artikel "4:134" 2, artikel "4:134" 3]
def Lastwijzigingsgrond.wijzigen (g : Lastwijzigingsgrond) (v : Lastverzoeker) (voorEigenRekening : Bool) : Bool := v != .ander && !voorEigenRekening && match g with
  | .gewijzigdeOmstandigheden na ong => na && ong
  | .doorInkorting | .overgegaan => true

/-- **Een last voor een goed doel kan alleen de belaste of het openbaar ministerie laten aanpassen, niet het goede doel zelf.** Wie een last van een ander overneemt, heeft geen verdere reden nodig. -/
theorem art4_134_goedDoel (g : Lastwijzigingsgrond) (b : Bool) : g.wijzigen .ander b = false ∧ Lastwijzigingsgrond.overgegaan.wijzigen .belaste false = true ∧
    art4_132_opvolger .erfgenaam false false = some .verkrijgersVanErfdeel ∧ (Lastwijzigingsgrond.gewijzigdeOmstandigheden false true).wijzigen .openbaarMinisterie false = false := by
  refine ⟨by simp [Lastwijzigingsgrond.wijzigen], by decide, by decide, by decide⟩

/-! ## Een stichting bij testament (art. 4:135) -/

/-- Wat een stichting in een uiterste wil wordt (art. 4:135). -/
@[artikel "4:135" 1, artikel "4:135" 2]
inductive Stichtingspositie where
  | erfgenaam
  | legataris
  /-- Lid 2: er is nog geen stichting; de gezamenlijke erfgenamen moeten haar oprichten. -/
  | lastTotOprichting
  deriving DecidableEq, Repr

/-- Art. 4:135 lid 1 en 2: alleen een notariële wil roept de stichting zelf in het leven. `none`: aan haar is niets vermaakt dat haar erfgenaam of legataris maakt. -/
@[artikel "4:135" 1, artikel "4:135" 2]
def art4_135_positie (notarieel : Bool) (m : Making) : Option Stichtingspositie :=
  if !notarieel then some .lastTotOprichting else if art4_115_erfstelling m then some .erfgenaam else if art4_117_legaat m then some .legataris else none

/-- Art. 4:135 lid 3: welke rechtbank de erfgenaam tot oprichting veroordeelt, op vordering van het openbaar ministerie. `woonplaatsNederland`: de laatste woonplaats van de erflater. -/
@[artikel "4:135" 3]
def art4_135_rechtbank (vorderingOM : Bool) (woonplaatsNederland : Bool) (rechtbankSterfhuis : String) : Option String := if !vorderingOM then none else some (if woonplaatsNederland then rechtbankSterfhuis else "Den Haag")

/-- **Wie bij de notaris een stichting opricht in zijn testament, laat een erfgenaam na die er meteen is; in een onderhandse wil is het een opdracht.** Weigeren de erfgenamen, dan kan alleen het openbaar ministerie naar de rechter. -/
theorem art4_135_stichting (m : Making) : art4_135_positie true .nalatenschapOfAandeel = some .erfgenaam ∧ art4_135_positie true .vorderingsrecht = some .legataris ∧ art4_135_positie false m = some .lastTotOprichting ∧
    art4_135_rechtbank false true "Rotterdam" = none ∧ art4_135_rechtbank true false "Rotterdam" = some "Den Haag" := ⟨by decide, by decide, rfl, rfl, rfl⟩

/-! ## Tijdsbepaling (art. 4:136) -/

/-- Een erfstelling "tot" of "vanaf" een tijdstip, of allebei achter elkaar (art. 4:136). -/
@[artikel "4:136" 1, artikel "4:136" 2]
structure Tijdserfstelling where
  /-- Wie het eerst zou erven. -/
  eerste : String
  /-- Wie het daarna zou krijgen; `none`: een ontbindende tijdsbepaling zonder vervolg, dan de erfgenamen bij versterf. -/
  daarna : Option String
  /-- Bij `none`: de erflater sloot vervreemden en verteren uit. -/
  verterenUitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Wat de wet ervan maakt. -/
@[artikel "4:136" 1, artikel "4:136" 2]
structure OmgezetteErfstelling where
  /-- Meteen erfgenaam. -/
  erfgenaam : String
  /-- Legataris van het vruchtgebruik voor de gestelde tijd. -/
  vruchtgebruiker : String
  magVerteren : Bool
  deriving DecidableEq, Repr

/-- Art. 4:136: de omzetting. -/
@[artikel "4:136" 1, artikel "4:136" 2]
def Tijdserfstelling.gelezenAls (t : Tijdserfstelling) : OmgezetteErfstelling :=
  { erfgenaam := t.daarna.getD "erfgenamen bij versterf", vruchtgebruiker := t.eerste, magVerteren := t.daarna.isNone && !t.verterenUitgesloten }

/-- **"Tien jaar voor mijn zus, dan voor mijn neef" maakt de neef meteen erfgenaam en de zus vruchtgebruiker.** Net zo leest de wet een overdracht voor bepaalde tijd (art. 3:85). Zegt het testament niet wie daarna komt, dan mag zij het ook opmaken. -/
theorem art4_136_tienJaar : (Tijdserfstelling.mk "zus" (some "neef") false).gelezenAls = ⟨"neef", "zus", false⟩ ∧ (Tijdserfstelling.mk "zus" none false).gelezenAls.magVerteren = true ∧ (Tijdserfstelling.mk "zus" none true).gelezenAls.magVerteren = false ∧
    TijdelijkeOverdracht.voorBepaaldeTijd.gelezenAls = .vruchtgebruikVerkrijger := by decide

/-! ## Voorwaarde (art. 4:137–4:141) -/

/-- Art. 4:137: moet wie onder een opschortende voorwaarde is bevoordeeld, nog bestaan als zij wordt vervuld? Ja, tenzij de wil of de aard iets anders zegt. -/
@[artikel "4:137"]
def art4_137_krijgt (bestaatBijOverlijden bestaatBijVervulling tegendeel : Bool) : Bool := bestaatBijOverlijden && (bestaatBijVervulling || tegendeel)

/-- **"Aan mijn neef, als hij afstudeert": sterft hij eerder, dan krijgen zijn erfgenamen niets.** -/
theorem art4_137_afstuderen : art4_137_krijgt true false false = false ∧ art4_137_krijgt true false true = true ∧ art4_137_krijgt false true false = false := by decide

/-- Wat de bezwaarde, die het vermaakte heeft tot de voorwaarde is vervuld, wil doen (art. 4:138). -/
@[artikel "4:138" 1, artikel "4:138" 2, artikel "4:138" 3]
inductive Bezwaardehandeling where
  /-- Lid 1: tegenover derden optreden, zoals huur innen of procederen. -/
  | tegenoverDerden
  /-- Lid 2: vervreemden of verteren. -/
  | vervreemdenOfVerteren
  deriving DecidableEq, Repr

/-- Art. 4:138: mag de bezwaarde dit? `verwachter`: er is een aansluitende erfstelling voor een ander. `erflater`: wat hij erover bepaalde. Zonder verwachter mag verteren tenzij het is uitgesloten (lid 3), met een verwachter alleen als het is toegestaan (lid 2). Of het tegenover de verwachter mag; naar buiten is hij de enige rechthebbende (lid 1). -/
@[artikel "4:138" 1, artikel "4:138" 2, artikel "4:138" 3]
def Bezwaardehandeling.mag (h : Bezwaardehandeling) (verwachter : Bool) (erflater : Option Bool) : Bool := match h with
  | .tegenoverDerden => true
  | .vervreemdenOfVerteren => erflater.getD !verwachter

/-- **Komt er na de zoon nog een kleinzoon aan de beurt, dan moet de zoon de erfenis bewaren; anders mag hij haar opmaken.** Het testament kan beide omdraaien. Voor het bewaren gelden de regels van vruchtgebruik, waar vervreemden evenmin zomaar mag. -/
theorem art4_138_bewaren : Bezwaardehandeling.vervreemdenOfVerteren.mag true none = false ∧ Bezwaardehandeling.vervreemdenOfVerteren.mag false none = true ∧ Bezwaardehandeling.vervreemdenOfVerteren.mag true (some true) = true ∧
    Bezwaardehandeling.tegenoverDerden.mag true none = true ∧ (Vruchtgebruikhandeling.vervreemden false).bevoegd = false := by decide

/-- Een voorwaarde bij een erfstelling, een legaat van een bepaald goed of een last, dertig jaar later (art. 4:140 en 4:141). -/
@[artikel "4:140" 1, artikel "4:140" 2, artikel "4:141", artikel "4:133" 3]
structure Langlopendevoorwaarde where
  soort : Voorwaarde
  overleden : Dag
  /-- Art. 4:141: een tweetrapsmaking: het vermaakte of wat ervan over is gaat bij de dood van de bezwaarde of eerder naar een verwachter die dat beleeft. -/
  tweetraps : Bool := false
  deriving DecidableEq, Repr

/-- Wat dertig jaar na het overlijden met een onvervulde voorwaarde gebeurt. -/
@[artikel "4:140" 1]
inductive Voorwaardelot where
  | loopt
  | beschikkingVervalt
  | voorwaardeVervalt
  deriving DecidableEq, Repr

/-- Art. 4:140 en 4:141: het lot op dag `op`. Het testament kan dit niet anders regelen. -/
@[artikel "4:140" 1, artikel "4:140" 2, artikel "4:141"]
def Langlopendevoorwaarde.lot (v : Langlopendevoorwaarde) (op : Dag) : Voorwaardelot :=
  if v.tweetraps || op < jarenLater v.overleden 30 then .loopt else match v.soort with
    | .opschortend => .beschikkingVervalt
    | .ontbindend => .voorwaardeVervalt

/-- **Na dertig jaar is de erfenis definitief van wie haar heeft**: een opschortende beschikking vervalt, een ontbindende voorwaarde ook. Alleen "na jouw dood aan mijn kleinkind" kan langer duren. -/
theorem art4_140_dertigJaar (s : Voorwaarde) : let o := Datum.nr ⟨1996, 3, 1⟩
    (Langlopendevoorwaarde.mk .opschortend o false).lot (Datum.nr ⟨2026, 3, 1⟩) = .beschikkingVervalt ∧ (Langlopendevoorwaarde.mk .ontbindend o false).lot (Datum.nr ⟨2026, 3, 1⟩) = .voorwaardeVervalt ∧
    (Langlopendevoorwaarde.mk s o false).lot (Datum.nr ⟨2026, 2, 28⟩) = .loopt ∧ ∀ d, (Langlopendevoorwaarde.mk s o true).lot d = .loopt := by
  refine ⟨by decide +kernel, by decide +kernel, by cases s <;> decide +kernel, fun d => by cases s <;> simp [Langlopendevoorwaarde.lot]⟩

/-- **De tweetrapsmaking kan ook een kind bevoordelen dat bij het overlijden nog niet geboren was** (art. 4:56 lid 2 en 3), een gewone voorwaardelijke making niet (art. 4:137). -/
theorem art4_141_ongeboren (b : Bool) : (Bevoordeelde.naEerste true true).kanKrijgen = true ∧ art4_137_krijgt false b b = false := ⟨rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
