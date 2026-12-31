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

/-- Art. 4:131 lid 1 en 2: kan de rechter het recht van deze belaste vervallen verklaren? Het gaat om het recht van een erfgenaam of legataris; een executeur heeft er geen. -/
@[artikel "4:131" 1, artikel "4:131" 2]
def art4_131_vervallenverklaring (belaste : Belaste) (lastNietUitgevoerd onmiddellijkBelanghebbend verzoek : Bool) : Bool := (belaste == .erfgenaam || belaste == .legataris) && lastNietUitgevoerd && onmiddellijkBelanghebbend && verzoek

/-- **"Verzorg mijn kat" is niet af te dwingen, maar wie het niet doet kan de erfenis kwijtraken**, als iemand die er direct belang bij heeft dat vraagt. Tot de uitspraak blijft hij erfgenaam. -/
theorem art4_131_kat (d op : Dag) (h : op < d) : art4_117_legaat .verplichting = false ∧ art4_131_houdtRecht (some d) op = true ∧ art4_131_houdtRecht (some d) d = false ∧
    art4_131_vervallenverklaring .erfgenaam true false true = false ∧ art4_131_vervallenverklaring .erfgenaam true true true = true ∧ art4_131_vervallenverklaring .legataris true true true = true ∧
    art4_131_vervallenverklaring .executeur true true true = false ∧ art4_131_vervallenverklaring .erfgenaam false true true = false ∧ art4_131_vervallenverklaring .erfgenaam true true false = false := by
  refine ⟨by decide, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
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

/-- Art. 4:134 lid 1 en 3: kan de rechter de last wijzigen of opheffen? `voorEigenRekening`: lid 3 met art. 6:258 lid 2 ("voor zover"). Wie de last overnam, geldt ook als belaste (art. 6:258 lid 3). Wat de uitspraak inhoudt en vanaf wanneer zij werkt, staat in `Erfrechtwijziging`. -/
@[artikel "4:134" 1, artikel "4:134" 3]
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

/-- Art. 4:135 lid 3: welke rechtbank degene op wie de last rust (een erfgenaam, legataris of executeur) tot oprichting veroordeelt, op vordering van het openbaar ministerie. `woonplaatsNederland`: de laatste woonplaats van de erflater. -/
@[artikel "4:135" 3]
def art4_135_rechtbank (vorderingOM : Bool) (woonplaatsNederland : Bool) (rechtbankSterfhuis : String) : Option String := if !vorderingOM then none else some (if woonplaatsNederland then rechtbankSterfhuis else "Den Haag")

/-- Hoe de stichting er toch komt als de belaste niet meewerkt (art. 4:135 lid 3, tweede zin). -/
@[artikel "4:135" 3]
inductive Oprichtingswijze where
  /-- De belaste richt haar zelf op; daarvoor is een notariële akte nodig (art. 2:286 lid 1). -/
  | doorBelaste
  /-- Het vonnis heeft dezelfde rechtskracht als een akte van de belaste. -/
  | vonnisAlsAkte
  /-- Een door de rechter aangewezen vertegenwoordiger verricht de handeling. -/
  | vertegenwoordiger
  deriving DecidableEq, Repr

/-- Art. 4:135 lid 3: kan het zo? De twee laatste wegen alleen als de rechter die in zijn vonnis bepaalt, dus na een veroordeling. -/
@[artikel "4:135" 3]
def Oprichtingswijze.mogelijk (veroordeeld : Bool) (rechterBepaalt : Option Oprichtingswijze) (o : Oprichtingswijze) : Bool := o == .doorBelaste || (veroordeeld && rechterBepaalt == some o)

/-- **Een koppige erfgenaam kan de stichting niet tegenhouden**: de rechter kan zijn vonnis in de plaats van de akte stellen. -/
theorem art4_135_koppig (r : Option Oprichtingswijze) : Oprichtingswijze.vonnisAlsAkte.mogelijk true (some .vonnisAlsAkte) = true ∧ Oprichtingswijze.vertegenwoordiger.mogelijk true (some .vonnisAlsAkte) = false ∧ Oprichtingswijze.vonnisAlsAkte.mogelijk false r = false ∧ Oprichtingswijze.doorBelaste.mogelijk false r = true := ⟨rfl, rfl, rfl, rfl⟩

/-- **Wie bij de notaris een stichting opricht in zijn testament, laat een erfgenaam na die er meteen is; in een onderhandse wil is het een opdracht.** Weigeren de erfgenamen, dan kan alleen het openbaar ministerie de oprichting afdwingen; een belanghebbende kan hun erfenis wel vervallen laten verklaren (art. 4:131). -/
theorem art4_135_stichting (m : Making) : art4_135_positie true .nalatenschapOfAandeel = some .erfgenaam ∧ art4_135_positie true .vorderingsrecht = some .legataris ∧ art4_135_positie false m = some .lastTotOprichting ∧
    art4_135_rechtbank false true "Rotterdam" = none ∧ art4_135_rechtbank true false "Rotterdam" = some "Den Haag" := ⟨by decide, by decide, rfl, rfl, rfl⟩

/-! ## Tijdsbepaling (art. 4:136) -/

/-- Een erfstelling "tot" of "vanaf" een tijdstip, of allebei achter elkaar (art. 4:136). -/
@[artikel "4:136" 1, artikel "4:136" 2]
structure Tijdserfstelling where
  /-- Wie het eerst zou erven. -/
  eerste : String
  /-- Wie het daarna zou krijgen; `none`: een ontbindende tijdsbepaling zonder vervolg. -/
  daarna : Option String
  /-- Aan wie het erfdeel zonder vervolg toevalt: de erfgenamen bij versterf, of door aanwas een andere erfgenaam uit het testament (art. 4:48). -/
  zonderVervolg : String := "erfgenamen bij versterf"
  /-- Wat de erflater over vervreemden en verteren bepaalde; `none`: niets. -/
  verteren : Option Bool := none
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

/-- Art. 4:136: de omzetting. Zonder vervolg mag de vruchtgebruiker vervreemden en verteren, tenzij de erflater dat uitsloot (lid 2); met een vervolg alleen als de erflater het toestond (art. 3:215). -/
@[artikel "4:136" 1, artikel "4:136" 2]
def Tijdserfstelling.gelezenAls (t : Tijdserfstelling) : OmgezetteErfstelling :=
  { erfgenaam := t.daarna.getD t.zonderVervolg, vruchtgebruiker := t.eerste, magVerteren := t.verteren.getD t.daarna.isNone }

/-- **"Tien jaar voor mijn zus, dan voor mijn neef" maakt de neef meteen erfgenaam en de zus vruchtgebruiker.** Net zo leest de wet een overdracht voor bepaalde tijd (art. 3:85). Zegt het testament niet wie daarna komt, dan mag zij het ook opmaken. -/
theorem art4_136_tienJaar : ({ eerste := "zus", daarna := some "neef" } : Tijdserfstelling).gelezenAls = ⟨"neef", "zus", false⟩ ∧ ({ eerste := "zus", daarna := none } : Tijdserfstelling).gelezenAls = ⟨"erfgenamen bij versterf", "zus", true⟩ ∧
    ({ eerste := "zus", daarna := none, verteren := some false } : Tijdserfstelling).gelezenAls.magVerteren = false ∧ ({ eerste := "zus", daarna := some "neef", verteren := some true } : Tijdserfstelling).gelezenAls.magVerteren = true ∧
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
  /-- Lid 2: wat hij jegens degene na hem met het vermaakte wil doen; daarvoor gelden de regels van vruchtgebruik (titel 8 van Boek 3). -/
  | alsVruchtgebruiker (h : Vruchtgebruikhandeling)
  /-- Lid 2 en 3: het vermaakte opmaken. -/
  | verteren
  deriving DecidableEq, Repr

/-- Art. 4:138 lid 2 en 3: wat de bezwaarde als vruchtgebruiker mag. Alleen de bevoegdheid om te vervreemden en te verteren (art. 3:215) komt hieruit; over stemmen of innen zegt het artikel niets anders dan titel 8. -/
@[artikel "4:138" 2, artikel "4:138" 3]
def art4_138_voorwaarden (verwachter : Bool) (erflater : Option Bool) (toestemming : Bool) : Vruchtgebruikvoorwaarden := { magVerteren := erflater.getD !verwachter, toestemmingOfMachtiging := toestemming }

/-- Art. 4:138: mag de bezwaarde dit? `verwachter`: er staat een ander klaar, door een aansluitende erfstelling of omdat de voorwaarde voor hem opschortend is; `false` alleen bij een ontbindende voorwaarde zonder vervolg (lid 3). `erflater`: wat hij over verteren en vrij vervreemden bepaalde. `toestemming`: van de verwachter, of een machtiging van de kantonrechter (art. 3:212). Zonder verwachter heeft hij de ruimere bevoegdheid
van art. 3:215 tenzij de erflater anders bepaalde (lid 3), met een verwachter alleen als die is toegekend (lid 2). Naar buiten is hij de enige rechthebbende (lid 1). -/
@[artikel "4:138" 1, artikel "4:138" 2, artikel "4:138" 3]
def Bezwaardehandeling.mag (h : Bezwaardehandeling) (verwachter : Bool) (erflater : Option Bool) (toestemming : Bool := false) : Bool := match h with
  | .tegenoverDerden => true
  | .verteren => Vertering.verteren.mag (art4_138_voorwaarden verwachter erflater toestemming)
  | .alsVruchtgebruiker v => v.bevoegd (art4_138_voorwaarden verwachter erflater toestemming)

/-- **Komt er na de zoon nog een kleinzoon aan de beurt, dan moet de zoon de erfenis bewaren; anders mag hij haar opmaken.** Het testament kan beide omdraaien, en met toestemming van de kleinzoon mag het huis ook weg. Gewoon beheer mag altijd, zoals bij vruchtgebruik. Toestemming om te verkopen is nog geen toestemming om op te maken, en wie mag opmaken krijgt daardoor geen stemrecht (art. 3:219). -/
theorem art4_138_bewaren (v : Bool) (e : Option Bool) : let verkopen : Bezwaardehandeling := .alsVruchtgebruiker (.vervreemden false false)
    verkopen.mag true none = false ∧ verkopen.mag false none = true ∧ verkopen.mag true (some true) = true ∧ verkopen.mag false (some false) = false ∧ verkopen.mag true none true = true ∧
    Bezwaardehandeling.verteren.mag false none = true ∧ Bezwaardehandeling.verteren.mag true none = false ∧ Bezwaardehandeling.verteren.mag true (some true) = true ∧
    Bezwaardehandeling.tegenoverDerden.mag v e = true ∧ (Bezwaardehandeling.alsVruchtgebruiker .beheren).mag v e = true ∧ Bezwaardehandeling.verteren.mag true none true = false ∧ (Bezwaardehandeling.alsVruchtgebruiker (.stemmen false)).mag v e = false ∧
    (Bezwaardehandeling.alsVruchtgebruiker (.vervreemden true true)).mag true none = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Waaraan een voorwaarde is toegevoegd (art. 4:133 lid 3 en 4:140). -/
@[artikel "4:140" 1, artikel "4:140" 2, artikel "4:133" 3]
inductive Voorwaardedrager where
  | erfstelling
  /-- Lid 2: een legaat van een bepaald goed der nalatenschap, of van een beperkt recht op zo'n goed. -/
  | legaatVanGoed
  /-- Een ander legaat, bijvoorbeeld van een geldsom. -/
  | anderLegaat
  /-- Een testamentaire last (art. 4:133 lid 3). -/
  | last
  deriving DecidableEq, Repr

/-- Art. 4:140 en 4:133 lid 3: geldt de grens van dertig jaar ervoor? -/
@[artikel "4:140" 1, artikel "4:140" 2, artikel "4:133" 3]
def Voorwaardedrager.dertigJaar (v : Voorwaardedrager) : Bool := v != .anderLegaat

/-- Een making onder ontbindende voorwaarde voor de een met een aansluitende making onder opschortende voorwaarde voor de ander (art. 4:141). -/
@[artikel "4:141"]
structure Tweetrapsmaking where
  /-- De making voor de verwachter sluit aan op die voor de bezwaarde. -/
  aansluitend : Bool := true
  /-- Het vermaakte, of wat ervan onverteerd is, gaat over bij het overlijden van de bezwaarde of op een eerder tijdstip. -/
  bijDoodBezwaardeOfEerder : Bool := true
  /-- De making geldt alleen als de verwachter dat tijdstip overleeft. -/
  alsVerwachterOverleeft : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4:141: valt zij buiten de grens van dertig jaar? -/
@[artikel "4:141"]
def Tweetrapsmaking.valtOnder141 (t : Tweetrapsmaking) : Bool := t.aansluitend && t.bijDoodBezwaardeOfEerder && t.alsVerwachterOverleeft

/-- Een voorwaarde bij een erfstelling, een legaat of een last, dertig jaar later (art. 4:140 en 4:141). -/
@[artikel "4:140" 1, artikel "4:140" 2, artikel "4:141", artikel "4:133" 3]
structure Langlopendevoorwaarde where
  soort : Voorwaarde
  overleden : Dag
  bij : Voorwaardedrager := .erfstelling
  tweetraps : Option Tweetrapsmaking := none
  /-- Hoeveel jaar het testament zelf noemt, als het van de dertig jaar wil afwijken. -/
  jarenVolgensTestament : Option Nat := none
  deriving DecidableEq, Repr

/-- Wat dertig jaar na het overlijden met een onvervulde voorwaarde gebeurt. -/
@[artikel "4:140" 1]
inductive Voorwaardelot where
  | loopt
  | beschikkingVervalt
  | voorwaardeVervalt
  deriving DecidableEq, Repr

/-- Art. 4:140 lid 1, tweede zin: hoe een beschikking ervoor staat die van de dertig jaar wil afwijken: nietig, als de grens geldt en zij een langere tijd noemt. Een kortere tijd is niet "hiermede strijdig". -/
@[artikel "4:140" 1]
def Langlopendevoorwaarde.afwijking (v : Langlopendevoorwaarde) : Geldigheid :=
  if v.bij.dertigJaar && !v.tweetraps.any (·.valtOnder141) && v.jarenVolgensTestament.any (30 < ·) then .nietig else .geldig

/-- Art. 4:133 lid 3, 4:140 en 4:141: het lot op dag `op`. Leeskeuze: "dertig jaren na het overlijden" is bereikt op de dertigste verjaardag van de sterfdag. Een langere tijd in het testament helpt niet; een kortere is hier niet uitgewerkt. -/
@[artikel "4:140" 1, artikel "4:140" 2, artikel "4:141", artikel "4:133" 3]
def Langlopendevoorwaarde.lot (v : Langlopendevoorwaarde) (op : Dag) : Voorwaardelot :=
  if !v.bij.dertigJaar || v.tweetraps.any (·.valtOnder141) || op < jarenLater v.overleden 30 then .loopt else match v.soort with
    | .opschortend => .beschikkingVervalt
    | .ontbindend => .voorwaardeVervalt

/-- **Na dertig jaar is de erfenis definitief van wie haar heeft**: een opschortende beschikking vervalt, een ontbindende voorwaarde ook. Alleen "na jouw dood aan mijn kleinkind" kan langer duren. -/
theorem art4_140_dertigJaar (s : Voorwaarde) : let o := Datum.nr ⟨1996, 3, 1⟩
    ({ soort := .opschortend, overleden := o } : Langlopendevoorwaarde).lot (Datum.nr ⟨2026, 3, 1⟩) = .beschikkingVervalt ∧ ({ soort := .ontbindend, overleden := o } : Langlopendevoorwaarde).lot (Datum.nr ⟨2026, 3, 1⟩) = .voorwaardeVervalt ∧
    ({ soort := s, overleden := o } : Langlopendevoorwaarde).lot (Datum.nr ⟨2026, 2, 28⟩) = .loopt ∧ ∀ d, ({ soort := s, overleden := o, tweetraps := some {} } : Langlopendevoorwaarde).lot d = .loopt := by
  refine ⟨by decide +kernel, by decide +kernel, by cases s <;> decide +kernel, fun d => by cases s <;> simp [Langlopendevoorwaarde.lot, Tweetrapsmaking.valtOnder141]⟩

/-- **Een testament kan de dertig jaar niet oprekken tot veertig**, ook niet bij een last. Voor een voorwaardelijk geldbedrag geldt de grens niet, en een making die pas overgaat als het kleinkind afstudeert, los van de dood van de eerste, is geen tweetrapsmaking die langer kan lopen. -/
theorem art4_140_veertig : let v : Langlopendevoorwaarde := { soort := .opschortend, overleden := Datum.nr ⟨1996, 3, 1⟩, jarenVolgensTestament := some 40 }; let op := Datum.nr ⟨2030, 1, 1⟩
    v.afwijking = .nietig ∧ v.lot op = .beschikkingVervalt ∧ { v with bij := .last }.lot op = .beschikkingVervalt ∧ { v with bij := .legaatVanGoed }.lot op = .beschikkingVervalt ∧ { v with bij := .anderLegaat }.lot op = .loopt ∧
    { v with bij := .anderLegaat }.afwijking = .geldig ∧ { v with jarenVolgensTestament := some 30 }.afwijking = .geldig ∧ { v with tweetraps := some {} }.afwijking = .geldig ∧ { v with tweetraps := some { bijDoodBezwaardeOfEerder := false } }.lot op = .beschikkingVervalt ∧
    { v with tweetraps := some { aansluitend := false } }.lot op = .beschikkingVervalt ∧ { v with tweetraps := some { alsVerwachterOverleeft := false } }.lot op = .beschikkingVervalt := by decide +kernel

/-- **Na een kind of een broer kan ook diens kind erven dat bij het overlijden nog niet geboren was** (art. 4:56 lid 2), en na een vriend het nog ongeboren kind van een vooroverleden broer (lid 3). Rechtstreeks, onder een gewone voorwaarde, kan een ongeborene niets krijgen (art. 4:56 lid 1). -/
theorem art4_141_ongeboren (b : Bool) : (Bevoordeelde.naEerste true true).kanKrijgen = true ∧ (Bevoordeelde.naEerste false true).kanKrijgen = false ∧ (Bevoordeelde.inPlaatsVanTweede true true true).kanKrijgen = true ∧ art4_137_krijgt false b b = false ∧ Bevoordeelde.nogNietBestaand.kanKrijgen = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Eenendertig jaar in het testament is al te lang**, en wie geen termijn noemt, schrijft niets ongeldigs. -/
theorem art4_140_eenendertig (o : Dag) : ({ soort := .opschortend, overleden := o, jarenVolgensTestament := some 31 } : Langlopendevoorwaarde).afwijking = .nietig ∧ ({ soort := .opschortend, overleden := o } : Langlopendevoorwaarde).afwijking = .geldig := ⟨rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
