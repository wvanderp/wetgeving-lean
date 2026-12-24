import Wetgeving.Rijk.Grondwet.H01.Grondslag
import Basis.Tijd

/-!
# Grondwet, hoofdstuk 1: Grondrechten (art. 6–9, 11 en 12)

De andere artikelen van dit hoofdstuk staan in `Gelijkheid.lean` (1–5), `Persoon.lean` (10, 13–15),
`Proces.lean` (16–18) en `SocialeGrondrechten.lean` (19–23).

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml` uit de
BWB-repository), geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001840/2024-02-09>

De APV en de Wet openbare manifestaties gebruiken dit hoofdstuk op deze plaatsen:

* art. 6 lid 2 ("buiten gebouwen en besloten plaatsen") begrenst in Wom art. 1 lid 2 het begrip
  openbare plaats, en daarmee APV 1:1 en alle APV-artikelen die ‘openbare plaats’ gebruiken;
* art. 6 lid 2 en art. 9 lid 2 noemen de drie doelen (gezondheid, verkeer, wanordelijkheden)
  die Wom art. 2 overneemt;
* art. 7 (vrijheid van meningsuiting) ligt onder APV 3:22 lid 2, onder de grens van APV 2:42
  lid 7 ("geen betrekking op de inhoud") en, via lid 4, onder het begrip handelsreclame;
* art. 12 (huisrecht) stelt de eisen waaraan het binnentreden onder APV 6:3 moet voldoen.

Wat een "besloten plaats", "handelsreclame" of "woning" is, en welk doel een regel feitelijk
dient, zijn invoergegevens: de Grondwet geeft daar geen definitie van. De Grondwet regelt
bevoegdheden van de wetgever; de modellen hieronder toetsen een beperkende regel of een handeling
aan de grenzen die de artikelen daaraan stellen.
-/

namespace Wetgeving.Grondwet

/-- De doelen waarvoor art. 6 lid 2 en art. 9 lid 2 regels toelaten: "ter bescherming van de
gezondheid, in het belang van het verkeer en ter bestrijding of voorkoming van
wanordelijkheden". -/
inductive Beperkingsdoel where
  | gezondheid
  | verkeer
  | wanordelijkheden
  deriving DecidableEq, Repr

/-- Een beperkende regel voor de uitoefening van een grondrecht. `doel` is het doel dat de regel
dient; `none` staat voor een ander doel (bijv. het uiterlijk aanzien van de gemeente). Welk doel
een regel dient, is een oordeel over de concrete regel. -/
structure Regel where
  grondslag : Grondslag
  doel : Option Beperkingsdoel
  deriving DecidableEq, Repr

/-! ## Art. 6: vrijheid van godsdienst en levensovertuiging -/

/-- Art. 6 lid 1: "Ieder heeft het recht zijn godsdienst of levensovertuiging, individueel of in
gemeenschap met anderen, vrij te belijden, behoudens ieders verantwoordelijkheid volgens de wet."
Het voorbehoud is "volgens de wet": alleen de formele wetgever kan de verantwoordelijkheid
achteraf (bijv. strafbaarheid) vastleggen. -/
@[artikel "6" 1]
def art6_lid1_beperkingMogelijk (g : Grondslag) : Bool := bijDeWet g

/-- De kenmerken van een plaats voor art. 6 lid 2. Wat een "besloten plaats" is, laat de
Grondwet open; volgens de toelichting bij de grondwetsherziening van 1983 gaat het om een
plaats die, zonder gebouw te zijn, door afscheiding van de openbare ruimte is afgesloten. Dat
oordeel is een invoergegeven. -/
@[artikel "6"]
structure Art6_Plaats where
  /-- De plaats is (in) een gebouw. -/
  gebouw : Bool := false
  /-- De plaats is een besloten plaats (open norm). -/
  beslotenPlaats : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6 lid 2: de plaats is een gebouw of besloten plaats. Wom art. 1 lid 2 neemt juist deze
plaatsen uit van het begrip openbare plaats. -/
@[artikel "6" 2]
def art6_lid2_gebouwOfBeslotenPlaats (p : Art6_Plaats) : Bool :=
  p.gebouw || p.beslotenPlaats

/-- Art. 6 lid 2: de plaats ligt "buiten gebouwen en besloten plaatsen". -/
@[artikel "6" 2]
def art6_lid2_buiten (p : Art6_Plaats) : Bool :=
  !art6_lid2_gebouwOfBeslotenPlaats p

/-- Art. 6 lid 2: "De wet kan ter zake van de uitoefening van dit recht buiten gebouwen en
besloten plaatsen regels stellen ter bescherming van de gezondheid, in het belang van het
verkeer en ter bestrijding of voorkoming van wanordelijkheden."

Een regel over de uitoefening van de godsdienstvrijheid op plaats `p` past binnen lid 2 als
hij een wettelijke grondslag heeft (delegatie toegestaan), een van de drie doelen dient en
een plaats buiten gebouwen en besloten plaatsen betreft. -/
@[artikel "6" 2]
def art6_lid2_regelToegestaan (r : Regel) (p : Art6_Plaats) : Bool :=
  bijOfKrachtensDeWet r.grondslag && r.doel.isSome && art6_lid2_buiten p

/-- Art. 6 lid 2: in een gebouw of besloten plaats geeft lid 2 geen grond voor regels, welk
doel de regel ook dient. -/
theorem art6_lid2_nietBinnen (r : Regel) (p : Art6_Plaats)
    (h : art6_lid2_gebouwOfBeslotenPlaats p = true) :
    art6_lid2_regelToegestaan r p = false := by
  simp [art6_lid2_regelToegestaan, art6_lid2_buiten, h]

/-- Art. 6 lid 2: een regel met een ander doel (bijv. welstand) valt buiten lid 2. -/
theorem art6_lid2_anderDoel (g : Grondslag) (p : Art6_Plaats) :
    art6_lid2_regelToegestaan ⟨g, none⟩ p = false := by
  simp [art6_lid2_regelToegestaan]

/-- Een kerkgebouw is een gebouw; een kerkhof met hek een besloten plaats. -/
example : art6_lid2_gebouwOfBeslotenPlaats { gebouw := true } = true := rfl
example : art6_lid2_gebouwOfBeslotenPlaats { beslotenPlaats := true } = true := rfl

/-- Een processie op straat kan krachtens de wet in het belang van het verkeer worden geregeld. -/
example : art6_lid2_regelToegestaan ⟨.krachtensWet, some .verkeer⟩ {} = true := rfl

/-! ## Art. 7: vrijheid van meningsuiting -/

/-- Het middel waarmee gedachten of gevoelens worden geopenbaard (art. 7 leden 1–3). -/
@[artikel "7"]
inductive Art7_Middel where
  /-- Lid 1: de drukpers (drukwerk, affiches, pamfletten). -/
  | drukpers
  /-- Lid 2: radio en televisie. -/
  | radioTelevisie
  /-- Lid 3: elk ander middel (spandoek, toespraak, film, internet, …). -/
  | ander
  deriving DecidableEq, Repr

/-- Een uiting. Of iets een openbaring van gedachten of gevoelens is, en of het handelsreclame
is (lid 4), zijn kwalificaties van de concrete uiting. -/
@[artikel "7"]
structure Art7_Uiting where
  middel : Art7_Middel
  /-- Het openbaren van gedachten of gevoelens. -/
  gedachtenOfGevoelens : Bool := true
  /-- Lid 4: het maken van handelsreclame. -/
  handelsreclame : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7 lid 4: "De voorgaande leden zijn niet van toepassing op het maken van handelsreclame."
De uiting valt onder de bescherming van de leden 1–3. -/
@[artikel "7" 4]
def art7_beschermd (u : Art7_Uiting) : Bool :=
  u.gedachtenOfGevoelens && !u.handelsreclame

/-- Art. 7 lid 1: een door de drukpers geopenbaarde gedachte of gevoel, geen handelsreclame.
Dit is de categorie die APV 3:22 lid 2 uitzondert. -/
@[artikel "7" 1]
def art7_lid1_drukpers (u : Art7_Uiting) : Bool :=
  art7_beschermd u && u.middel == .drukpers

/-- Een preventieve eis: voorafgaand verlof (leden 1 en 3) of voorafgaand toezicht (lid 2).
`betreftInhoud`: de eis is gesteld wegens de inhoud van de uiting. -/
@[artikel "7"]
structure Art7_VoorafgaandeEis where
  betreftInhoud : Bool
  deriving DecidableEq, Repr

/-- Art. 7 leden 1–4: de Grondwet verbiedt deze voorafgaande eis voor deze uiting.

* lid 1 — drukpers: "Niemand heeft voorafgaand verlof nodig", zonder voorbehoud over de inhoud;
* lid 2 — radio en televisie: "geen voorafgaand toezicht op de inhoud";
* lid 3 — andere middelen: geen voorafgaand verlof "wegens de inhoud daarvan";
* lid 4 — handelsreclame valt buiten deze leden.

Interpretatiekeuze: lid 1 is letterlijk gemodelleerd. Volgens vaste rechtspraak (HR
28 november 1950, NJ 1951/137, Tilburgse APV) mag een lagere regelgever de verspreiding van
drukwerk wel inhoudsneutraal regelen, zolang het gebruik van het middel niet geheel wordt
onmogelijk gemaakt; zie `art7_lid1_verspreidingsregelToegestaan`. -/
@[artikel "7"]
def art7_voorafgaandeEisVerboden (u : Art7_Uiting) (e : Art7_VoorafgaandeEis) : Bool :=
  art7_beschermd u &&
    match u.middel with
    | .drukpers => true
    | .radioTelevisie => e.betreftInhoud
    | .ander => e.betreftInhoud

/-- Art. 7 lid 1 met de rechtspraak over het verspreidingsrecht: een regel over de verspreiding
van drukwerk is toegestaan als hij de inhoud niet betreft en het gebruik van het
verspreidingsmiddel niet geheel onmogelijk maakt (open norm). -/
@[artikel "7" 1]
def art7_lid1_verspreidingsregelToegestaan (betreftInhoud maaktMiddelGeheelOnmogelijk : Bool) :
    Bool :=
  !betreftInhoud && !maaktMiddelGeheelOnmogelijk

/-- Art. 7 lid 4: voor handelsreclame verbiedt art. 7 geen enkele voorafgaande eis. -/
theorem art7_lid4_handelsreclame (u : Art7_Uiting) (e : Art7_VoorafgaandeEis)
    (h : u.handelsreclame = true) : art7_voorafgaandeEisVerboden u e = false := by
  simp [art7_voorafgaandeEisVerboden, art7_beschermd, h]

/-- Art. 7 leden 2 en 3: een inhoudsneutrale eis is voor andere middelen dan de drukpers niet
verboden. -/
theorem art7_lid3_inhoudsneutraal (u : Art7_Uiting) (h : u.middel ≠ .drukpers) :
    art7_voorafgaandeEisVerboden u ⟨false⟩ = false := by
  cases hm : u.middel <;> simp_all [art7_voorafgaandeEisVerboden]

/-- Art. 7 lid 1: voor drukwerk is elk voorafgaand verlof verboden, ook een inhoudsneutraal. -/
example : art7_voorafgaandeEisVerboden { middel := .drukpers } ⟨false⟩ = true := rfl

/-- Art. 7 lid 3: een verlof voor een spandoek wegens de tekst erop is verboden. -/
example : art7_voorafgaandeEisVerboden { middel := .ander } ⟨true⟩ = true := rfl

/-- Art. 7 lid 1 en lid 3: "behoudens ieders verantwoordelijkheid volgens de wet". Achteraf, bijvoorbeeld door
strafbaarstelling, mag alleen de formele wetgever de uitingsvrijheid beperken; zie `art6_lid1_beperkingMogelijk`
voor dezelfde woorden. -/
@[artikel "7" 1, artikel "7" 3]
def art7_beperkingAchterafMogelijk (g : Grondslag) : Bool := bijDeWet g

/-- Art. 7 lid 2, eerste zin: "De wet stelt regels omtrent radio en televisie." -/
@[artikel "7" 2]
def art7_lid2_regels : Opdracht := ⟨.regelen, true⟩

vereist Mediawet2008 voor art7_lid2_regels omdat "de regels over radio en televisie"

/-- Art. 7 lid 3, tweede zin: "De wet kan het geven van vertoningen toegankelijk voor personen jonger dan zestien jaar
regelen ter bescherming van de goede zeden." Een keuring vooraf mag dus, maar alleen voor een vertoning die voor hen
toegankelijk is, en alleen met dat doel. Bij radio en televisie staat lid 2 daaraan in de weg. -/
@[artikel "7" 3]
def art7_lid3_vertoningsregel (g : Grondslag) (middel : Art7_Middel) (toegankelijkVanafLeeftijd : Nat)
    (terBeschermingGoedeZeden : Bool) : Bool :=
  Wetsterm.regelen.toegestaan g && middel == .ander && decide (toegankelijkVanafLeeftijd < 16) &&
    terBeschermingGoedeZeden

/-- Voor een vertoning vanaf zestien jaar geeft lid 3 geen grond voor regels, welk doel zij ook dienen. -/
theorem art7_lid3_vanafZestien (g : Grondslag) (m : Art7_Middel) (n : Nat) (z : Bool) (h : 16 ≤ n) :
    art7_lid3_vertoningsregel g m n z = false := by
  simp [art7_lid3_vertoningsregel, Nat.not_lt.2 h]

/-! ## Art. 8: vereniging -/

/-- Art. 8: "Het recht tot vereniging wordt erkend. Bij de wet kan dit recht worden beperkt in
het belang van de openbare orde." Alleen de formele wetgever, en alleen voor de openbare orde. -/
@[artikel "8"]
def art8_beperkingToegestaan (g : Grondslag) (inBelangOpenbareOrde : Bool) : Bool :=
  bijDeWet g && inBelangOpenbareOrde

/-- Art. 8: een gemeentelijke verordening kan het verenigingsrecht niet zelfstandig beperken. -/
theorem art8_nietKrachtensWet (b : Bool) : art8_beperkingToegestaan .krachtensWet b = false := rfl

/-! ## Art. 9: vergadering en betoging -/

/-- De twee rechten van art. 9 lid 1. -/
@[artikel "9"]
inductive Art9_Recht where
  | vergadering
  | betoging
  deriving DecidableEq, Repr

/-- Art. 9 lid 1: het recht "wordt erkend, behoudens ieders verantwoordelijkheid volgens de wet". Een beperking achteraf
komt van de formele wetgever, voor vergadering en betoging gelijk. -/
@[artikel "9" 1]
def art9_lid1_beperkingAchterafMogelijk (_ : Art9_Recht) (g : Grondslag) : Bool := bijDeWet g

/-- Art. 9 lid 2: "De wet kan regels stellen ter bescherming van de gezondheid, in het belang van
het verkeer en ter bestrijding of voorkoming van wanordelijkheden." Anders dan art. 6 lid 2
geldt dit ook in gebouwen en besloten plaatsen; de Wom maakt dat onderscheid zelf (art. 8). -/
@[artikel "9" 2]
def art9_lid2_regelToegestaan (r : Regel) : Bool :=
  bijOfKrachtensDeWet r.grondslag && r.doel.isSome

/-- Art. 6 lid 2 en art. 9 lid 2 hanteren dezelfde doelen; buiten gebouwen en besloten plaatsen
vallen de toetsen samen. -/
theorem art6_lid2_buiten_is_art9_lid2 (r : Regel) (p : Art6_Plaats)
    (h : art6_lid2_buiten p = true) :
    art6_lid2_regelToegestaan r p = art9_lid2_regelToegestaan r := by
  simp [art6_lid2_regelToegestaan, art9_lid2_regelToegestaan, h]

/-! ## Art. 11: onaantastbaarheid van het lichaam -/

/-- Art. 11: "Ieder heeft, behoudens bij of krachtens de wet te stellen beperkingen, recht op
onaantastbaarheid van zijn lichaam." -/
@[artikel "11"]
def art11_beperkingToegestaan (g : Grondslag) : Bool := bijOfKrachtensDeWet g

/-! ## Art. 12: huisrecht -/

/-- Een gerechtvaardigde reden om het verslag van lid 3 uit te stellen. -/
@[artikel "12"]
inductive Art12_UitstelBelang where
  | nationaleVeiligheid
  | strafvordering
  deriving DecidableEq, Repr

/-- Wat er met het schriftelijk verslag van lid 3 is gebeurd. `bijWetGeregeld` geeft aan dat het
uitstel of het achterwege laten berust op een regel of geval "bij de wet" bepaald. -/
@[artikel "12"]
inductive Art12_Verslag where
  /-- "zo spoedig mogelijk een schriftelijk verslag … verstrekt" -/
  | zoSpoedigMogelijkVerstrekt
  /-- Uitgesteld in het belang van de nationale veiligheid of de strafvordering. -/
  | uitgesteld (belang : Art12_UitstelBelang) (bijWetGeregeld : Bool)
  /-- Achterwege gelaten: de nationale veiligheid verzet zich blijvend. -/
  | achterwegeGelaten (bijWetBepaaldGeval : Bool)
  /-- Niet (tijdig) verstrekt zonder grond. -/
  | nietVerstrekt
  deriving DecidableEq, Repr

/-- Een binnentreden. `gevalBijOfKrachtensWet` en `aangewezenBijOfKrachtensWet` zijn de twee
eisen van lid 1; welke regeling ze vervult, blijft buiten dit model (bijv. APV 6:3). -/
@[artikel "12"]
structure Art12_Binnentreden where
  woning : Bool := true
  toestemmingBewoner : Bool := false
  /-- Lid 1: het geval is bij of krachtens de wet bepaald. -/
  gevalBijOfKrachtensWet : Bool
  /-- Lid 1: de binnentreder is bij of krachtens de wet daartoe aangewezen. -/
  aangewezenBijOfKrachtensWet : Bool
  /-- Lid 2: voorafgaande legitimatie. -/
  legitimatieVooraf : Bool
  /-- Lid 2: voorafgaande mededeling van het doel. -/
  doelMedegedeeld : Bool
  /-- Lid 2: een bij de wet gestelde uitzondering op de vormvereisten is van toepassing. -/
  wettelijkeUitzonderingLid2 : Bool := false
  /-- Lid 3: het verslag. -/
  verslag : Art12_Verslag
  deriving DecidableEq, Repr

/-- Art. 12 is van toepassing: binnentreden in een woning zonder toestemming van de bewoner. -/
@[artikel "12"]
def art12_zonderToestemming (b : Art12_Binnentreden) : Bool :=
  b.woning && !b.toestemmingBewoner

/-- Art. 12 lid 1: "Het binnentreden in een woning zonder toestemming van de bewoner is alleen
geoorloofd in de gevallen bij of krachtens de wet bepaald, door hen die daartoe bij of krachtens
de wet zijn aangewezen." -/
@[artikel "12" 1]
def art12_lid1_grondslag (b : Art12_Binnentreden) : Bool :=
  b.gevalBijOfKrachtensWet && b.aangewezenBijOfKrachtensWet

/-- Art. 12 lid 2: "Voor het binnentreden overeenkomstig het eerste lid zijn voorafgaande
legitimatie en mededeling van het doel van het binnentreden vereist, behoudens bij de wet
gestelde uitzonderingen." -/
@[artikel "12" 2]
def art12_lid2_vormNageleefd (b : Art12_Binnentreden) : Bool :=
  b.wettelijkeUitzonderingLid2 || (b.legitimatieVooraf && b.doelMedegedeeld)

/-- Art. 12 lid 3: verslag zo spoedig mogelijk; uitstel alleen voor nationale veiligheid of
strafvordering volgens bij de wet te stellen regels; achterwege laten alleen in bij de wet te
bepalen gevallen. -/
@[artikel "12" 3]
def art12_lid3_verslagNageleefd (b : Art12_Binnentreden) : Bool :=
  match b.verslag with
  | .zoSpoedigMogelijkVerstrekt => true
  | .uitgesteld _ bijWet => bijWet
  | .achterwegeGelaten bijWet => bijWet
  | .nietVerstrekt => false

/-- Art. 12: het binnentreden voldoet aan het huisrecht. Met toestemming, of buiten een
woning, stelt art. 12 geen eisen. -/
@[artikel "12"]
def art12_geoorloofd (b : Art12_Binnentreden) : Bool :=
  !art12_zonderToestemming b ||
    (art12_lid1_grondslag b && art12_lid2_vormNageleefd b && art12_lid3_verslagNageleefd b)

/-- Art. 12 lid 1: zonder wettelijke grondslag is binnentreden zonder toestemming nooit
geoorloofd, ook niet met legitimatie en verslag. -/
theorem art12_lid1_vereist (b : Art12_Binnentreden) (hz : art12_zonderToestemming b = true)
    (hg : art12_lid1_grondslag b = false) : art12_geoorloofd b = false := by
  simp [art12_geoorloofd, hz, hg]

/-- Art. 12 lid 2: een bevoegdheid alleen is niet genoeg; zonder legitimatie (en zonder
wettelijke uitzondering) is het binnentreden niet geoorloofd. -/
theorem art12_lid2_vereist (b : Art12_Binnentreden) (hz : art12_zonderToestemming b = true)
    (hu : b.wettelijkeUitzonderingLid2 = false) (hl : b.legitimatieVooraf = false) :
    art12_geoorloofd b = false := by
  simp [art12_geoorloofd, art12_lid2_vormNageleefd, hz, hu, hl]

/-- Met toestemming van de bewoner stelt art. 12 geen eisen. -/
theorem art12_toestemming (b : Art12_Binnentreden) (h : b.toestemmingBewoner = true) :
    art12_geoorloofd b = true := by
  simp [art12_geoorloofd, art12_zonderToestemming, h]

end Wetgeving.Grondwet
