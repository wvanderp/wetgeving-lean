import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Enquete
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.FusieVennootschapBesluit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvStemmen

/-!
# Burgerlijk Wetboek Boek 2, titel 7: wat fusie, splitsing en omzetting over de grens delen (1): van kennisgeving tot verzet

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Afdeling 3A (fusie, art. 2:333b–2:333l), afdeling 6 (splitsing, art. 2:334jj–2:334yy) en titel 7a (omzetting, art. 2:335–2:335p) hebben voor een groot deel dezelfde tekst. Die staat hier onder de nummers van de
fusie. Wat verschilt, is een argument. De notaris staat in `GrensoverschrijdendNotaris.lean`, de medezeggenschap in `GrensoverschrijdendeMedezeggenschap.lean`, en wat alleen voor de fusie geldt in `GrensoverschrijdendeFusie.lean`.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:333e lid 1: "uiterlijk vijf werkdagen voor de datum": de vijfde werkdag voor de dag van het besluit is de laatste dag; die dag zelf telt niet mee. Werkdagen zijn de dagen die volgens de Algemene termijnenwet meetellen.
  Andere lezing: er moeten vijf volle werkdagen tussen liggen, en dan is de zesde de laatste.
- Art. 2:333e lid 2: "Tegelijkertijd": een vergeten kennisgeving mag net als de andere stukken worden aangevuld (kop van `Herstructurering.lean`), maar uiterlijk op de laatste dag voor opmerkingen: daarna kondigt zij niets meer aan.
  Andere lezing: later dan het voorstel is altijd te laat.
- Art. 2:333e lid 1: "onmiddellijk na ontvangst" is dezelfde dag, zoals bij art. 2:314 lid 4.
- Art. 2:333e lid 1 en 2:314 lid 4: een opmerking of advies dat te laat op kantoor is neergelegd, is een gebrek dat kan worden hersteld: bij een verklaring binnen de termijn die de notaris geeft (art. 2:333i lid 6), en bij een akte tot die akte. Andere lezing: wat niet onmiddellijk is
  neergelegd, blijft een gebrek.
- Art. 2:333f lid 6: het voorstel is "beschikbaar" vanaf de dag waarop de vennootschap het bij het register neerlegde. Andere lezing: zodra het is opgesteld.
- Art. 2:333f lid 7: opmerkingen van losse werknemers hoeven niet te worden aangehecht: het lid noemt alleen de ondernemingsraad en de vereniging. Hoeft er volgens lid 8 geen toelichting te komen, dan is er niets om aan te hechten.
- Art. 2:333f lid 2 onder a–e en g, 2:333d onder f en 2:333g lid 2 en 3: deze gaan over de schadeloosstelling "bij toepassing van artikel 333h" en zijn alleen nodig als dat artikel geldt. Andere lezing: ook anders, en dan staat er dat er geen
  schadeloosstelling is.
- Art. 2:333f lid 3 en 8 tegenover art. 2:313 lid 4: stemmen alle aandeelhouders in, dan vervalt alleen hun eigen deel. De toelichting voor de werknemers blijft, want lid 8 zegt precies wanneer er geen toelichting nodig is.
  Andere lezing: art. 2:313 lid 4 blijft ernaast gelden, en dan raken de werknemers hun deel kwijt door een afspraak van de aandeelhouders.
- Art. 2:333f lid 4 onder a en c: maatregelen hoeven er alleen in als die er zijn ("in voorkomend geval"), en de invloed op dochtermaatschappijen alleen als er dochters zijn. Andere lezing: de toelichting zegt dan dat het er niet is.
- Art. 2:333g lid 2: "vóór de aankondiging" is voor de eerste aankondiging door een van de partijen, ook als het voorstel later is gewijzigd: daarna zit de fusie in de prijs. Andere lezing: de laatste aankondiging.
- Art. 2:333g lid 2: geldt er een eigen regel voor de waarde van de aandelen of voor de schadeloosstelling, dan hoeft de accountant voor wie daaraan gebonden is niet ook naar de marktprijs of de waarde te kijken. Een regel over alleen de ruilverhouding verandert dat niet, en een overeenkomst waar niet elke
  aandeelhouder partij bij is ook niet. Andere lezing: hij kijkt altijd ook daarnaar.
- Art. 2:333gb lid 2 met 2:317 lid 3: sluiten de statuten wijziging uit, dan zijn "de stemmen van alle stemgerechtigde … aandeelhouders" nodig. Dat is meer dan 90% van de stemmen en ook meer dan 90% van het kapitaal. Over de grens zijn dan 90% van de stemmen én 90% van het kapitaal nodig.
  Andere lezing: 90% van de stemmen in een vergadering met een lage opkomst is genoeg.
- Art. 2:333gb lid 2: de twee grenzen gelden elk voor zich: eisen de statuten meer dan 90% van de stemmen, dan is 90% genoeg, en eisen zij meer dan 90% van het kapitaal, dan is 90% genoeg. Andere lezing: door "of" is het halen van een van
  beide grenzen altijd genoeg, ook als de statuten allebei eisen.
- Art. 2:333h lid 1: een verzoek van voor het besluit telt niet; de maand begint met "de datum van het besluit". Andere lezing: de maand is alleen een laatste dag.
- Art. 2:333h lid 1: "aandelen zonder stemrecht" zijn aandelen waarvoor niemand kan stemmen, door de statuten (art. 2:228 lid 5) of door de wet, zoals die van een dochter (art. 2:24d). Heeft een vruchtgebruiker of pandhouder het stemrecht, dan is er een stem, en hoort het aandeel er niet bij. Andere lezing:
  het gaat om de houder; kan hij zelf niet stemmen, dan kan hij eruit.
- Art. 2:333h lid 4 en 6: een verkrijger die pas bij de fusie wordt opgericht, is er nog niet en wordt niet opgeroepen. Andere lezing: de deskundigen wachten tot zij er is.
- Art. 2:333h lid 4: de schadeloosstelling is "aanvullend": de deskundigen kunnen haar hoger maken, niet lager. Andere lezing: lid 5 zegt dat zij de hoogte bepalen, en lid 4 mist het verbod van lid 6, dus lager kan ook.
- Art. 2:333h lid 6 en 7: een bepaling die slechter is dan het voorstel verandert niets, voor niemand. Andere lezing: alleen "de verzoekende aandeelhouder" is beschermd. Wat slechter is, hangt af van de kant: wie in een verdwijnende vennootschap zit, wil meer nieuwe aandelen per oud
  aandeel; wie in de vennootschap zit die de aandelen toekent, minder, want zijn eigen aandeel verwatert.
- Art. 2:333h lid 7: ook de aandeelhouder van de vennootschap die de aandelen toekent, wordt in geld gecompenseerd: voor het deel dat zijn aandelen bij de bepaalde verhouding meer waard waren geweest. De wet noemt geen berekening. Andere lezing: "bijbetaling" is er alleen voor wie nieuwe aandelen kreeg.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De kennisgeving en de opmerkingen (art. 2:333e) -/

/-- De zoveelste werkdag voor een dag (Algemene termijnenwet art. 1 en 3). -/
@[artikel "2:333e" 1]
def grensWerkdagVoor (d : Dag) : Nat → Option Dag
  | 0 => some d
  | n + 1 => (grensWerkdagVoor d n).bind AlgemeneTermijnenwet.vorigeWerkdag

/-- Art. 2:333e lid 1: de laatste dag voor opmerkingen: "uiterlijk vijf werkdagen voor de datum waarop … een besluit" wordt genomen. -/
@[artikel "2:333e" 1]
def grensOpmerkingenTot (besluitOp : Dag) : Option Dag := grensWerkdagVoor besluitOp 5

/-- **Wie iets van de fusie vindt, moet dat een week eerder zeggen, en rond Nieuwjaar nog eerder.** Voor een besluit op vrijdag 2 oktober 2026 kan het tot en met vrijdag 25 september; op maandag 28 september is het te laat. Voor een besluit op
maandag 4 januari 2027 is donderdag 24 december de laatste dag, door Kerst, Nieuwjaar en twee weekenden. -/
theorem art2_333e_lid1_werkdagen : grensOpmerkingenTot (Datum.nr ⟨2026, 10, 2⟩) = some (Datum.nr ⟨2026, 9, 25⟩) ∧ grensOpmerkingenTot (Datum.nr ⟨2027, 1, 4⟩) = some (Datum.nr ⟨2026, 12, 24⟩) := by decide +kernel

/-- Voor wie de kennisgeving is, en wie opmerkingen kan maken. -/
@[artikel "2:333e" 1, artikel "2:333f" 6]
inductive Grenskring where
  | aandeelhouders | schuldeisers | ondernemingsraad | werknemers
  deriving DecidableEq, Repr

/-- Art. 2:333e lid 1 en 2:333f lid 6: "de ondernemingsraad of, indien bij de door de vennootschap in stand gehouden onderneming een ondernemingsraad ontbreekt", de werknemers. -/
@[artikel "2:333e" 1, artikel "2:333f" 6]
def grensWerknemerskant (heeftOndernemingsraad : Bool) : Grenskring := if heeftOndernemingsraad then .ondernemingsraad else .werknemers

/-- Art. 2:333e lid 1: aan wie de kennisgeving is gericht. -/
@[artikel "2:333e" 1]
def grensGeadresseerden (heeftOndernemingsraad : Bool) : List Grenskring := [.aandeelhouders, .schuldeisers, grensWerknemerskant heeftOndernemingsraad]

/-- De kennisgeving van het bestuur van één vennootschap. Waar en wanneer zij ligt, staat bij de neergelegde stukken (`Titel7Stuk.kennisgeving`). -/
@[artikel "2:333e" 1, artikel "2:333e" 3]
structure Grenskennisgeving where
  gerichtAan : List Grenskring
  /-- Zij zegt dat men bij de vennootschap opmerkingen kan indienen, en tot wanneer. -/
  vermeldtOpmerkingen : Bool
  /-- Lid 3: de aankondiging in de Staatscourant noemt naast de stukken ook "de kennisgeving". -/
  inAankondiging : Bool
  deriving DecidableEq, Repr

/-- Art. 2:333e lid 1 en 3: de kennisgeving is volledig, en staat in de aankondiging. -/
@[artikel "2:333e" 1, artikel "2:333e" 3]
def Grenskennisgeving.volledig (k : Grenskennisgeving) (heeftOndernemingsraad : Bool) : Bool :=
  (grensGeadresseerden heeftOndernemingsraad).all k.gerichtAan.contains && k.vermeldtOpmerkingen && k.inAankondiging

/-- Art. 2:333e lid 2: de kennisgeving ligt bij het handelsregister en, met art. 2:314 lid 2, op kantoor, uiterlijk op de laatste dag voor opmerkingen. -/
@[artikel "2:333e" 2]
def grensKennisgevingLigt (n : Titel7Neerlegging) (partij : Nat) (besluitOp : Dag) : Bool :=
  (grensOpmerkingenTot besluitOp).any fun tot => (n.registerdag (.kennisgeving partij)).any (· ≤ tot) && n.ligtOpKantoor (.kennisgeving partij) tot

/-- Art. 2:333e lid 2, tweede zin: "Lid 2 van artikel 314 is van overeenkomstige toepassing": wie de kennisgeving van partij `partij` op kantoor mag inzien. `kring` en `langer`: zie `Titel7Inzager.mag`. Het afschrift volgt dan uit `Titel7Inzager.afschrift`. -/
@[artikel "2:333e" 2]
def grensKennisgevingInzage (n : Titel7Neerlegging) (partij : Nat) (wie : Titel7Inzager) (kring : List Titel7Inzager) (langer : Bool) (vanKracht : Option Dag) (op : Dag) : Bool :=
  n.plaats.goed n.heeftKantoor && (n.kantoordag (.kennisgeving partij)).any fun d => wie.mag kring d langer vanKracht op

/-- **Een aandeelhouder mag de kennisgeving op kantoor lezen en krijgt op papier een afschrift; een schuldeiser kan naar het register.** Ligt zij er nog niet, dan is er niets te zien. Na de fusie kan het bij de verkrijger nog zes maanden. -/
theorem art2_333e_lid2_inzage : let d := Datum.nr ⟨2026, 9, 1⟩; let v := Datum.nr ⟨2026, 12, 1⟩; let n : Titel7Neerlegging := { registerOp := d, bijRegister := [.kennisgeving 1], kantoorOp := some d, opKantoor := [.kennisgeving 1], plaats := .kantoor }
    let mag (wie : Titel7Inzager) := grensKennisgevingInzage n 1 wie [] false none
    mag .lidOfAandeelhouder d = true ∧ mag .lidOfAandeelhouder (d - 1) = false ∧ mag .ander d = false ∧ grensKennisgevingInzage n 2 .lidOfAandeelhouder [] false none d = false ∧ grensKennisgevingInzage { n with plaats := .elders } 1 .lidOfAandeelhouder [] false none d = false ∧
    grensKennisgevingInzage { n with opKantoor := [] } 1 .lidOfAandeelhouder [] false none d = false ∧ grensKennisgevingInzage n 1 .lidOfAandeelhouder [] false (some v) v = false ∧ grensKennisgevingInzage n 1 .lidOfAandeelhouder [] true (some v) v = true ∧
    Titel7Inzager.lidOfAandeelhouder.afschrift (mag .lidOfAandeelhouder d) false false = .opPapier ∧ Titel7Inzager.ander.afschrift (mag .ander d) false false = .geen := by decide +kernel

/-- **De ondernemingsraad komt in de plaats van de werknemers.** Is er een, dan is een brief aan alleen de werknemers niet genoeg; is er geen, dan is een brief aan de raad niet genoeg. Aandeelhouders en schuldeisers mogen nooit ontbreken, en
ook de Staatscourant moet de kennisgeving noemen. -/
theorem art2_333e_lid1_gericht : let k (w : List Grenskring) : Grenskennisgeving := ⟨w, true, true⟩; let alles := [Grenskring.aandeelhouders, .schuldeisers, .ondernemingsraad]
    (k alles).volledig true = true ∧ (k alles).volledig false = false ∧ (k [.aandeelhouders, .schuldeisers, .werknemers]).volledig false = true ∧ (k [.aandeelhouders, .schuldeisers, .werknemers]).volledig true = false ∧
    (k [.aandeelhouders, .ondernemingsraad]).volledig true = false ∧ (k [.schuldeisers, .ondernemingsraad]).volledig true = false ∧
    { k alles with vermeldtOpmerkingen := false }.volledig true = false ∧ { k alles with inAankondiging := false }.volledig true = false := by decide

/-- **Een vergeten kennisgeving kan nog, zolang er nog opmerkingen kunnen komen.** Zij moet bij het register én op kantoor liggen. -/
theorem art2_333e_lid2_ligt : let d := Datum.nr ⟨2026, 9, 1⟩; let tot := Datum.nr ⟨2026, 9, 25⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let k := Titel7Stuk.kennisgeving 1
    let n (register kantoor : List Titel7Stuk) (later : List Titel7Aanvulling) : Titel7Neerlegging := { registerOp := d, bijRegister := register, kantoorOp := some d, opKantoor := kantoor, plaats := .kantoor, aanvullingen := later }
    grensKennisgevingLigt (n [k] [k] []) 1 twee = true ∧ grensKennisgevingLigt (n [k] [] []) 1 twee = false ∧ grensKennisgevingLigt (n [] [k] []) 1 twee = false ∧ grensKennisgevingLigt (n [k] [k] []) 2 twee = false ∧
    grensKennisgevingLigt (n [] [] [⟨tot, [k], [k]⟩]) 1 twee = true ∧ grensKennisgevingLigt (n [] [] [⟨tot + 1, [k], [k]⟩]) 1 twee = false := by decide +kernel

/-- Een opmerking over het voorstel, bij de vennootschap waar de indiener bij hoort. -/
@[artikel "2:333e" 1]
structure Grensopmerking where
  van : Grenskring
  ontvangenOp : Dag
  /-- De dag waarop zij op het adres van art. 2:314 lid 2 is neergelegd. `none`: niet. -/
  neergelegdOp : Option Dag
  /-- Art. 2:333f lid 7: zij is op schrift, en aan de toelichting gehecht. -/
  schriftelijk : Bool
  gehecht : Bool
  deriving DecidableEq, Repr

/-- Art. 2:333e lid 1: deze opmerking telt: van iemand aan wie de kennisgeving is gericht, en op tijd. -/
@[artikel "2:333e" 1]
def Grensopmerking.telt (o : Grensopmerking) (heeftOndernemingsraad : Bool) (besluitOp : Dag) : Bool := (grensGeadresseerden heeftOndernemingsraad).contains o.van && (grensOpmerkingenTot besluitOp).any (o.ontvangenOp ≤ ·)

/-- Art. 2:314 lid 4 en 2:333e lid 1: een opmerking of advies van dag `ontvangen` is uiterlijk op dag `uiterlijk` neergelegd, of het verzuim is uiterlijk op dag `hersteld` goedgemaakt. `hersteld`: `none` als herstel niet kan. -/
@[artikel "2:333e" 1, artikel "2:314" 4]
def grensOpTijdNeergelegd (ontvangen uiterlijk : Dag) (neergelegdOp hersteld : Option Dag) : Bool := neergelegdOp.any fun d => decide (ontvangen ≤ d) && (decide (d ≤ uiterlijk) || hersteld.any (d ≤ ·))

/-- Art. 2:333e lid 1, tweede zin: elke opmerking die telt, is "onmiddellijk na ontvangst neergelegd", of het verzuim is op tijd hersteld. -/
@[artikel "2:333e" 1]
def grensOpmerkingenNeergelegd (os : List Grensopmerking) (heeftOndernemingsraad : Bool) (besluitOp : Dag) (hersteld : Option Dag) : Bool :=
  os.all fun o => !o.telt heeftOndernemingsraad besluitOp || grensOpTijdNeergelegd o.ontvangenOp o.ontvangenOp o.neergelegdOp hersteld

/-- Art. 2:333e lid 1, derde zin: wie een opmerking mag inzien: "De tweede tot en met de vijfde zin van lid 2 van artikel 314 zijn van overeenkomstige toepassing". `kring` en `langer`: zie `Titel7Inzager.mag`. Het afschrift volgt dan uit
`Titel7Inzager.afschrift`. -/
@[artikel "2:333e" 1]
def Grensopmerking.inzage (o : Grensopmerking) (wie : Titel7Inzager) (kring : List Titel7Inzager) (langer : Bool) (vanKracht : Option Dag) (op : Dag) : Bool := o.neergelegdOp.any fun d => wie.mag kring d langer vanKracht op

/-- **Een opmerking van een schuldeiser mag de aandeelhouder lezen, maar een andere schuldeiser niet.** Na de fusie kan dat bij de verkrijger nog zes maanden. Een opmerking die te laat kwam, hoeft er niet te liggen. Wie haar te laat neerlegt, kan dat herstellen zolang er een termijn voor herstel loopt. -/
theorem art2_333e_lid1_opmerking : let tot := Datum.nr ⟨2026, 9, 25⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let o : Grensopmerking := ⟨.schuldeisers, tot, some tot, true, false⟩; let v := Datum.nr ⟨2026, 11, 1⟩
    o.inzage .lidOfAandeelhouder [] false none twee = true ∧ o.inzage .ander [] false none twee = false ∧ o.inzage .lidOfAandeelhouder [] false (some v) v = false ∧ o.inzage .lidOfAandeelhouder [] true (some v) v = true ∧
    o.inzage .lidOfAandeelhouder [] true (some v) (Datum.nr ⟨2027, 4, 30⟩) = true ∧ o.inzage .lidOfAandeelhouder [] true (some v) (Datum.nr ⟨2027, 5, 1⟩) = false ∧
    grensOpmerkingenNeergelegd [o] true twee none = true ∧ grensOpmerkingenNeergelegd [{ o with neergelegdOp := none }] true twee none = false ∧ grensOpmerkingenNeergelegd [{ o with neergelegdOp := some (tot + 1) }] true twee none = false ∧
    grensOpmerkingenNeergelegd [⟨.schuldeisers, tot + 1, none, true, false⟩] true twee none = true ∧ grensOpmerkingenNeergelegd [⟨.werknemers, tot, none, true, false⟩] true twee none = true ∧ grensOpmerkingenNeergelegd [⟨.werknemers, tot, none, true, false⟩] false twee none = false ∧
    grensOpmerkingenNeergelegd [{ o with neergelegdOp := some (tot + 1) }] true twee (some (tot + 1)) = true ∧ grensOpmerkingenNeergelegd [{ o with neergelegdOp := some (tot + 2) }] true twee (some (tot + 1)) = false ∧ grensOpmerkingenNeergelegd [{ o with neergelegdOp := some (tot - 1) }] true twee none = false := by decide +kernel

/-! ## De toelichting (art. 2:333f) -/

/-- Art. 2:333f lid 3 en 2:333g lid 4: "alle aandelen in het kapitaal van de … vennootschap, uitgezonderd de aandelen gehouden door de vennootschap of haar dochtermaatschappijen, worden gehouden door één aandeelhouder". Zijn de houders niet bekend,
dan is dat niet zo. -/
@[artikel "2:333f" 3, artikel "2:333g" 4]
def grensEnigeAandeelhouder (c : Concern) (n : Nat) : Bool :=
  (((c.belangen.filter fun b => b.van == n && !(n :: c.dochters n).contains b.houder).map (·.houder)).eraseDups).length == 1

/-- Art. 2:333f lid 3: "de aandeelhouders van de … vennootschap daarmee instemmen": allemaal. Zijn zij niet bekend, dan staat dat niet vast. -/
@[artikel "2:333f" 3]
def grensAllenStemmenIn (houders instemmers : List Nat) : Bool := !houders.isEmpty && houders.all instemmers.contains

/-- Hoeveel werknemers een vennootschap heeft, en hoeveel daarvan tot het bestuur behoren. -/
@[artikel "2:333f" 5]
structure Grenspersoneel where
  vennootschap : Nat
  werknemers : Nat
  inBestuur : Nat
  deriving DecidableEq, Repr

/-- Art. 2:333f lid 3: het deel voor de aandeelhouders is nodig. -/
@[artikel "2:333f" 3]
def grensAandeelhoudersdeelNodig (c : Concern) (n : Nat) (houders instemmers : List Nat) : Bool := !grensAllenStemmenIn houders instemmers && !grensEnigeAandeelhouder c n

/-- Art. 2:333f lid 5: het deel voor de werknemers is nodig: niet als "alle werknemers van de … vennootschap en, in voorkomend geval, van haar dochtermaatschappijen tot het bestuur behoren" of er geen werknemers zijn. Van wie niets is
opgegeven, is dat niet bekend en blijft het deel nodig. -/
@[artikel "2:333f" 5]
def grensWerknemersdeelNodig (c : Concern) (n : Nat) (personeel : List Grenspersoneel) : Bool :=
  !(n :: c.dochters n).all fun v => (personeel.find? (·.vennootschap == v)).any fun p => decide (p.werknemers ≤ p.inBestuur)

/-- **Een eigen aandeel of een aandeel bij de dochter verandert niets aan de enige aandeelhouder, een tweede aandeelhouder wel.** Dit is ruimer dan "alle aandelen" van art. 2:333: daar telt een eigen aandeel wel mee. -/
theorem art2_333f_lid3_enige : let b (h v : Nat) : Belang := { houder := h, van := v, lidOfAandeelhouder := true, stemmen := 60 }; let c (bs : List Belang) : Concern := ⟨[⟨1, 100, 0, 0, 100⟩, ⟨3, 100, 0, 0, 100⟩], bs⟩
    grensEnigeAandeelhouder (c [b 8 1]) 1 = true ∧ grensEnigeAandeelhouder (c [b 8 1, b 1 1]) 1 = true ∧ grensEnigeAandeelhouder (c [b 8 1, b 3 1, b 1 3]) 1 = true ∧ grensEnigeAandeelhouder (c [b 8 1, b 3 1]) 1 = false ∧
    grensEnigeAandeelhouder (c [b 8 1, b 8 1]) 1 = true ∧ grensEnigeAandeelhouder (c []) 1 = false ∧
    ({ partijen := [fusiePartij 7 .beslotenVennootschap [], fusiePartij 1 .beslotenVennootschap [7, 1]], verkrijger := .partij 7 } : Fusie).eigenDochter (fusiePartij 1 .beslotenVennootschap [7, 1]) = false := by decide +kernel

/-- **De toelichting voor de werknemers vervalt niet doordat de aandeelhouders dat willen.** Zij vervalt alleen als elke werknemer, ook bij een dochter, in het bestuur zit, of als er geen werknemers zijn. -/
theorem art2_333f_lid5_dga : let b (h v : Nat) : Belang := { houder := h, van := v, lidOfAandeelhouder := true, stemmen := 60 }; let c : Concern := ⟨[⟨1, 100, 0, 0, 100⟩, ⟨3, 100, 0, 0, 100⟩], [b 8 1, b 1 3]⟩
    grensWerknemersdeelNodig c 1 [⟨1, 1, 1⟩, ⟨3, 0, 0⟩] = false ∧ grensWerknemersdeelNodig c 1 [⟨1, 2, 1⟩, ⟨3, 0, 0⟩] = true ∧ grensWerknemersdeelNodig c 1 [⟨1, 1, 1⟩, ⟨3, 1, 0⟩] = true ∧ grensWerknemersdeelNodig c 1 [⟨1, 1, 1⟩] = true ∧
    grensWerknemersdeelNodig ⟨[⟨1, 100, 0, 0, 100⟩], [b 8 1]⟩ 1 [⟨1, 0, 0⟩] = false ∧
    grensAandeelhoudersdeelNodig c 1 [8] [] = false ∧ grensAandeelhoudersdeelNodig ⟨[], [b 8 1, b 9 1]⟩ 1 [8, 9] [8, 9] = false ∧ grensAandeelhoudersdeelNodig ⟨[], [b 8 1, b 9 1]⟩ 1 [8, 9] [8] = true ∧
    grensAandeelhoudersdeelNodig ⟨[], []⟩ 1 [] [] = true := by decide +kernel

/-- Wat de toelichting aan de werknemers vertelt. -/
@[artikel "2:333f" 4]
inductive Grenswerknemerspunt where
  /-- a: "de gevolgen van de fusie voor de arbeidsrelaties". -/
  | arbeidsrelaties
  /-- a: "in voorkomend geval, alle maatregelen om die arbeidsrelaties te borgen". -/
  | maatregelen
  /-- b: "materiële wijzigingen van de toepasselijke arbeidsvoorwaarden of van vestigingsplaatsen". -/
  | arbeidsvoorwaarden | vestigingsplaatsen
  /-- c: hoe dat alles "van invloed" is op dochtermaatschappijen. -/
  | dochters
  deriving DecidableEq, Repr

/-- Wat afdeling 3A aan de toelichting van één bestuur toevoegt. Of het één stuk is of twee, mag het bestuur kiezen (lid 1); hier staat alleen wat erin staat. -/
@[artikel "2:333f" 1, artikel "2:333f" 2, artikel "2:333f" 4]
structure Grenstoelichting where
  /-- Lid 2 onder a–e: de methoden voor de schadeloosstelling, of er bijzondere moeilijkheden waren (`none`: niet opgegeven), en wat erover is gezegd. Het zijn dezelfde vijf punten als in art. 2:327. -/
  methoden : List String
  bijzondereMoeilijkheden : Option Bool
  overSchadeloosstelling : List Titel7Ruilmededeling
  /-- f. -/
  gevolgenAandeelhouders : Bool
  /-- g: "de rechten en de rechtsmiddelen … op grond van artikel 333h". -/
  rechtsmiddelen : Bool
  /-- Lid 4. Leeg: er is geen deel voor de werknemers. -/
  voorWerknemers : List Grenswerknemerspunt
  /-- Er komen maatregelen om de arbeidsrelaties te borgen. `none`: niet opgegeven. -/
  maatregelen : Option Bool
  deriving DecidableEq, Repr

/-- Art. 2:333f lid 2: het deel voor de aandeelhouders is volledig. `uittreden`: een aandeelhouder kan schadeloosstelling vragen (art. 2:333h). -/
@[artikel "2:333f" 2]
def Grenstoelichting.aandeelhoudersdeel (t : Grenstoelichting) (uittreden : Bool) : Bool :=
  t.gevolgenAandeelhouders && (!uittreden || (titel7RuilmededelingenVolledig t.methoden t.bijzondereMoeilijkheden t.overSchadeloosstelling && t.rechtsmiddelen))

/-- Art. 2:333f lid 4: wat de werknemers moeten lezen. -/
@[artikel "2:333f" 4]
def grensWerknemerspunten (maatregelen heeftDochters : Bool) : List Grenswerknemerspunt :=
  [.arbeidsrelaties, .arbeidsvoorwaarden, .vestigingsplaatsen] ++ (if maatregelen then [.maatregelen] else []) ++ if heeftDochters then [.dochters] else []

/-- Art. 2:333f lid 4: het deel voor de werknemers is volledig. -/
@[artikel "2:333f" 4]
def Grenstoelichting.werknemersdeel (t : Grenstoelichting) (heeftDochters : Bool) : Bool := t.maatregelen.any fun m => (grensWerknemerspunten m heeftDochters).all t.voorWerknemers.contains

/-- Art. 2:333f lid 1, 3, 5 en 8: de toelichting heeft elk deel dat nodig is (`voorAandeelhouders`, `voorWerknemers`). Zijn beide delen niet nodig, dan is er geen toelichting vereist. `algemeen`: wat art. 2:313 lid 1 in elke toelichting vraagt.
`ruil`: wat art. 2:327 aan de aandeelhouders laat vertellen; lid 3 noemt dat artikel ook. -/
@[artikel "2:333f" 1, artikel "2:333f" 3, artikel "2:333f" 5, artikel "2:333f" 8]
def Grenstoelichting.inOrde (t : Grenstoelichting) (voorAandeelhouders voorWerknemers uittreden heeftDochters algemeen ruil : Bool) : Bool :=
  (!(voorAandeelhouders || voorWerknemers) || algemeen) && (!voorAandeelhouders || (ruil && t.aandeelhoudersdeel uittreden)) && (!voorWerknemers || t.werknemersdeel heeftDochters)

/-- Voor voorbeelden: een volledige toelichting met één methode. -/
def grensToelichting : Grenstoelichting :=
  { methoden := ["beurswaarde"], bijzondereMoeilijkheden := some false, overSchadeloosstelling := titel7Ruilmededelingen ["beurswaarde"] false, gevolgenAandeelhouders := true, rechtsmiddelen := true
    voorWerknemers := [.arbeidsrelaties, .maatregelen, .arbeidsvoorwaarden, .vestigingsplaatsen, .dochters], maatregelen := some true }

/-- **Zonder uittreedrecht hoeft de toelichting niets over een schadeloosstelling te zeggen, maar wel over de gevolgen.** Bij twee methoden hoort ook een oordeel over hun gewicht, en bijzondere moeilijkheden moeten worden genoemd. -/
theorem art2_333f_lid2_onderdelen : let t := grensToelichting; let kaal := { t with methoden := [], overSchadeloosstelling := [], rechtsmiddelen := false }
    t.aandeelhoudersdeel true = true ∧ kaal.aandeelhoudersdeel true = false ∧ kaal.aandeelhoudersdeel false = true ∧ { kaal with gevolgenAandeelhouders := false }.aandeelhoudersdeel false = false ∧
    { t with rechtsmiddelen := false }.aandeelhoudersdeel true = false ∧ { t with bijzondereMoeilijkheden := none }.aandeelhoudersdeel true = false ∧ { t with bijzondereMoeilijkheden := some true }.aandeelhoudersdeel true = false ∧
    [Titel7Ruilmededeling.methode "beurswaarde", .past "beurswaarde", .waardering "beurswaarde"].all (fun m => { t with overSchadeloosstelling := t.overSchadeloosstelling.filter (· != m) }.aandeelhoudersdeel true == false) = true ∧
    { t with methoden := ["beurswaarde", "winst"], overSchadeloosstelling := (titel7Ruilmededelingen ["beurswaarde", "winst"] false).filter (· != Titel7Ruilmededeling.gewicht) }.aandeelhoudersdeel true = false ∧
    { t with methoden := ["beurswaarde", "winst"], overSchadeloosstelling := titel7Ruilmededelingen ["beurswaarde", "winst"] false }.aandeelhoudersdeel true = true := by decide

/-- **De werknemers horen wat er met hun werk, hun voorwaarden en hun werkplek gebeurt.** Wat er niet is, hoeft er niet in: geen maatregelen, geen dochters. -/
theorem art2_333f_lid4_onderdelen : let t := grensToelichting; let zonder (p : Grenswerknemerspunt) := { t with voorWerknemers := t.voorWerknemers.filter (· != p) }
    t.werknemersdeel true = true ∧ [Grenswerknemerspunt.arbeidsrelaties, .maatregelen, .arbeidsvoorwaarden, .vestigingsplaatsen, .dochters].all (fun p => (zonder p).werknemersdeel true == false) = true ∧
    (zonder .dochters).werknemersdeel false = true ∧ { zonder .maatregelen with maatregelen := some false }.werknemersdeel true = true ∧ { t with maatregelen := none }.werknemersdeel true = false := by decide

/-- **Alleen als geen van beide delen nodig is, mag de toelichting helemaal ontbreken (lid 8).** -/
theorem art2_333f_lid8_allebei (a w uit dochters : Bool) : let leeg : Grenstoelichting := ⟨[], none, [], false, false, [], none⟩
    leeg.inOrde a w uit dochters false false = (!a && !w) ∧ grensToelichting.inOrde a w uit dochters true true = true ∧ grensToelichting.inOrde true w uit dochters true false = false ∧ grensToelichting.inOrde false w uit dochters true false = true := by
  cases a <;> cases w <;> cases uit <;> cases dochters <;> decide

/-- Art. 2:333f lid 6: de laatste dag waarop de toelichting en een beschikbaar voorstel elektronisch toegankelijk moeten worden: "uiterlijk zes weken voor de datum" van het besluit. -/
@[artikel "2:333f" 6]
def grensToegankelijkOp (besluitOp : Dag) : Dag := besluitOp - 42

/-- Sinds wanneer een stuk elektronisch toegankelijk is, per kring. -/
@[artikel "2:333f" 6]
structure Grenstoegang where
  toelichting : List (Grenskring × Dag)
  voorstel : List (Grenskring × Dag)
  deriving DecidableEq, Repr

/-- Art. 2:333f lid 6: de toelichting (als die nodig is) en "indien beschikbaar" het voorstel zijn "uiterlijk zes weken voor" het besluit elektronisch toegankelijk voor de aandeelhouders en voor de ondernemingsraad of de werknemers.
`voorstelOp`: de dag waarop de vennootschap het voorstel neerlegde. Was dat later dan zes weken ervoor, dan was het nog niet beschikbaar. -/
@[artikel "2:333f" 6]
def Grenstoegang.inOrde (g : Grenstoegang) (toelichtingNodig heeftOndernemingsraad : Bool) (voorstelOp : Option Dag) (besluitOp : Dag) : Bool :=
  let voor (l : List (Grenskring × Dag)) := [Grenskring.aandeelhouders, grensWerknemerskant heeftOndernemingsraad].all fun k => l.any fun (wie, d) => wie == k && decide (d + 42 ≤ besluitOp)
  (!toelichtingNodig || voor g.toelichting) && (voorstelOp.any (fun d => decide (besluitOp < d + 42)) || voor g.voorstel)

/-- **De toelichting moet er zes weken voor het besluit zijn, twee weken eerder dan het voorstel zelf.** Voor een besluit op 13 oktober 2026 is 1 september de laatste dag. Was het voorstel dan nog niet klaar, dan hoeft dat nog niet. -/
theorem art2_333f_lid6_zesWeken : let een := Datum.nr ⟨2026, 9, 1⟩; let besluit := Datum.nr ⟨2026, 10, 13⟩; let allen (d : Dag) := [(Grenskring.aandeelhouders, d), (.ondernemingsraad, d)]
    grensToegankelijkOp besluit = een ∧ (Grenstoegang.mk (allen een) (allen een)).inOrde true true (some een) besluit = true ∧ (Grenstoegang.mk (allen (een + 1)) (allen een)).inOrde true true (some een) besluit = false ∧
    (Grenstoegang.mk (allen (een + 1)) (allen een)).inOrde false true (some een) besluit = true ∧ (Grenstoegang.mk (allen een) (allen (een + 1))).inOrde true true (some een) besluit = false ∧
    (Grenstoegang.mk (allen een) []).inOrde true true (some (een + 1)) besluit = true ∧ (Grenstoegang.mk (allen een) (allen een)).inOrde true false (some een) besluit = false ∧
    (Grenstoegang.mk [(.aandeelhouders, een)] (allen een)).inOrde true true (some een) besluit = false ∧ (Grenstoegang.mk [(.ondernemingsraad, een)] (allen een)).inOrde true true (some een) besluit = false ∧
    titel7BesluitKan (some een) (Datum.nr ⟨2026, 10, 2⟩) = true := by decide +kernel

/-- Een advies of opmerkingen van de werknemers, wanneer het op kantoor is neergelegd (`none`: niet), en of het aan de toelichting is gehecht. -/
@[artikel "2:333f" 7, artikel "2:314" 4]
structure Grensadvies where
  van : Titel7Adviseur
  schriftelijk : Bool
  ontvangenOp : Dag
  neergelegdOp : Option Dag
  gehecht : Bool
  deriving DecidableEq, Repr

/-- Art. 2:314 lid 4: elk schriftelijk advies ligt op kantoor: "tegelijk met het voorstel tot fusie of onmiddellijk na ontvangst" (`Titel7Adviseur.neerleggenOp`), of dat verzuim is op tijd hersteld. `voorstelOp`: de dag waarop de partij het voorstel neerlegde. -/
@[artikel "2:314" 4]
def grensAdviezenNeergelegd (as : List Grensadvies) (c : Concern) (partij : Nat) (vorm : Rechtsvorm) (voorstelOp hersteld : Option Dag) : Bool :=
  voorstelOp.any fun v => as.all fun a => (a.van.neerleggenOp c partij vorm a.schriftelijk a.ontvangenOp v).all fun u => grensOpTijdNeergelegd a.ontvangenOp u a.neergelegdOp hersteld

/-- Art. 2:333f lid 7: dit advies moet aan de toelichting worden gehecht: het is schriftelijk, en van de ondernemingsraad of van een vereniging met leden bij de vennootschap of haar dochter. De medezeggenschapsraad van art. 2:314 lid 4 noemt dit
lid niet. -/
@[artikel "2:333f" 7]
def Grensadvies.moetGehecht (a : Grensadvies) (c : Concern) (partij : Nat) : Bool := a.schriftelijk && a.van.telt c partij && match a.van with
  | .medezeggenschapsraad _ => false
  | _ => true

/-- Art. 2:333f lid 7 met 2:333e lid 1: deze opmerking over de kennisgeving moet aan de toelichting worden gehecht: zij is schriftelijk, op tijd, en van de ondernemingsraad. -/
@[artikel "2:333f" 7]
def Grensopmerking.moetGehecht (o : Grensopmerking) (heeftOndernemingsraad : Bool) (besluitOp : Dag) : Bool := o.schriftelijk && o.van == .ondernemingsraad && o.telt heeftOndernemingsraad besluitOp

/-- Art. 2:333f lid 7 en 8: alle adviezen en opmerkingen die moeten, zijn gehecht. Is er geen toelichting nodig, dan is er niets om aan te hechten. -/
@[artikel "2:333f" 7, artikel "2:333f" 8]
def grensAdviezenGehecht (as : List Grensadvies) (os : List Grensopmerking) (c : Concern) (partij : Nat) (toelichtingNodig heeftOndernemingsraad : Bool) (besluitOp : Dag) : Bool :=
  !toelichtingNodig || (as.all (fun a => !a.moetGehecht c partij || a.gehecht) && os.all fun o => !o.moetGehecht heeftOndernemingsraad besluitOp || o.gehecht)

/-- **Het advies van een medezeggenschapsraad ligt wel op kantoor (art. 2:314 lid 4), maar hoeft niet aan de toelichting vast.** Dat van de ondernemingsraad en de vakbond moet allebei. -/
theorem art2_333f_lid7_medezeggenschapsraad : let c : Concern := ⟨[], []⟩; let a (v : Titel7Adviseur) : Grensadvies := ⟨v, true, 5, some 5, false⟩; let ok (x : Grensadvies) := grensAdviezenGehecht [x] [] c 1 true true 100
    let ligt (x : Grensadvies) := grensAdviezenNeergelegd [x] c 1 .beslotenVennootschap (some 3) none; let m := a (.medezeggenschapsraad [1])
    ok (a (.ondernemingsraad [1])) = false ∧ ok (a (.werknemersvereniging [1])) = false ∧ ok m = true ∧ ok { a (.ondernemingsraad [1]) with schriftelijk := false } = true ∧ ok { a (.ondernemingsraad [1]) with gehecht := true } = true ∧ ok (a (.ondernemingsraad [2])) = true ∧
    grensAdviezenGehecht [a (.ondernemingsraad [1])] [] c 1 false true 100 = true ∧ ligt m = true ∧ ligt { m with neergelegdOp := none } = false ∧ ligt { m with neergelegdOp := some 6 } = false ∧ ligt { m with schriftelijk := false, neergelegdOp := none } = true ∧
    ligt { m with van := .ondernemingsraad [2], neergelegdOp := none } = true ∧ grensAdviezenNeergelegd [{ m with neergelegdOp := some 9 }] c 1 .beslotenVennootschap (some 9) none = true ∧ grensAdviezenNeergelegd [{ m with neergelegdOp := some 9 }] c 1 .beslotenVennootschap (some 3) (some 9) = true := by decide

/-- **Ook wat de ondernemingsraad op de kennisgeving antwoordt, gaat aan de toelichting vast**, als het op schrift en op tijd is. Opmerkingen van schuldeisers of losse werknemers niet. Is er geen toelichting nodig, dan hoeft het ook niet. -/
theorem art2_333f_lid7_opmerkingen : let tot := Datum.nr ⟨2026, 9, 25⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let o : Grensopmerking := ⟨.ondernemingsraad, tot, some tot, true, false⟩; let ok (o : Grensopmerking) (nodig raad : Bool) := grensAdviezenGehecht [] [o] ⟨[], []⟩ 1 nodig raad twee
    ok o true true = false ∧ ok { o with gehecht := true } true true = true ∧ ok o false true = true ∧ ok { o with schriftelijk := false } true true = true ∧ ok { o with ontvangenOp := tot + 1 } true true = true ∧ ok { o with van := .schuldeisers } true true = true ∧
    ok { o with van := .werknemers } true false = true := by decide +kernel

/-! ## De accountant over de schadeloosstelling (art. 2:333g lid 2–4) -/

/-- Waarover een eigen regel in statuten of een overeenkomst gaat. -/
@[artikel "2:333g" 2, artikel "2:333h" 4, artikel "2:333h" 6]
inductive Grenswaardeonderwerp where
  | waardeAandelen | schadeloosstelling | ruilverhouding
  deriving DecidableEq, Repr

/-- Een bepaling of "een duidelijke maatstaf" in de statuten, of in een overeenkomst tussen de vennootschap en aandeelhouders. -/
@[artikel "2:333g" 2, artikel "2:333h" 4, artikel "2:333h" 6]
structure Grenswaarderegel where
  over : Grenswaardeonderwerp
  /-- De aandeelhouders die partij zijn bij de overeenkomst. `none`: de regel staat in de statuten en geldt voor iedereen. -/
  partijen : Option (List Nat)
  deriving DecidableEq, Repr

/-- Art. 2:333g lid 2 en 2:333h lid 4 en 6: wie dit onderwerp bepaalt, moet zich aan deze regel houden: hij gaat over dit onderwerp of over de waarde van de aandelen. -/
@[artikel "2:333g" 2, artikel "2:333h" 4, artikel "2:333h" 6]
def Grenswaarderegel.geldtVoor (r : Grenswaarderegel) (o : Grenswaardeonderwerp) : Bool := r.over == .waardeAandelen || r.over == o

/-- Art. 2:333g lid 2 en 2:333h lid 4 en 6: het stuk is opgesteld "met inachtneming daarvan": elke regel die voor dit onderwerp geldt, is gevolgd. -/
@[artikel "2:333g" 2, artikel "2:333h" 4, artikel "2:333h" 6]
def grensRegelsGevolgd (regels gevolgd : List Grenswaarderegel) (o : Grenswaardeonderwerp) : Bool := (regels.filter (·.geldtVoor o)).all gevolgd.contains

/-- Waarmee de accountant rekening hield. -/
@[artikel "2:333g" 2]
inductive Grenswaardering where
  /-- "de eventuele marktprijs van de aandelen in de verdwijnende vennootschappen", van deze dag. -/
  | marktprijs (van : Dag)
  /-- "de waarde van de vennootschappen", en of die "exclusief de gevolgen van de voorgestelde fusie" en "volgens algemeen aanvaarde waarderingsmethoden" is bepaald. -/
  | waarde (zonderGevolgen aanvaardeMethode : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:333g lid 2: deze waardering deugt: een prijs van "vóór de aankondiging" (`aangekondigd`: de eerste), of een waarde zonder de gevolgen van de fusie. -/
@[artikel "2:333g" 2]
def Grenswaardering.goed (aangekondigd : Dag) : Grenswaardering → Bool
  | .marktprijs d => decide (d < aangekondigd)
  | .waarde zonder aanvaard => zonder && aanvaard

/-- Art. 2:333g lid 2: de dag van de eerste aankondiging van het voorstel door een van de partijen, in welke ronde en welk blad ook. `none`: er is niets aangekondigd. -/
@[artikel "2:333g" 2]
def grensEersteAankondiging (rondes : List (List Titel7Ronde)) : Option Dag := (rondes.flatMap fun ps => ps.filterMap fun r => r.aankondiging.map (·.op)).min?

/-- Wat afdeling 3A aan het werk van een accountant toevoegt (`basis`: art. 2:328). -/
@[artikel "2:333g" 2, artikel "2:333g" 3]
structure Grensaccountant where
  basis : Titel7Accountant
  /-- Zijn oordeel of de voorgestelde schadeloosstelling redelijk is; `none`: dat ontbreekt. -/
  schadeloosstellingRedelijk : Option Bool
  waarderingen : List Grenswaardering
  /-- De eigen regels uit statuten of overeenkomst waaraan hij zich hield. Welke er gelden, is een feit van de vennootschap. -/
  gevolgd : List Grenswaarderegel
  /-- Lid 3: zijn oordeel over de mededelingen van art. 2:333f lid 2 onder a–e; `none`: dat ontbreekt. -/
  oordeelSchadeloosstelling : Option Bool
  deriving DecidableEq, Repr

/-- Art. 2:333g lid 2: zijn verklaring over de schadeloosstelling is in orde. `regels`: de eigen regels die gelden. Alleen als een daarvan voor elke houder de waarde of de schadeloosstelling bepaalt, hoeft hij niet ook naar de marktprijs of de waarde te kijken. `houders`: leeg als zij niet bekend zijn. -/
@[artikel "2:333g" 2]
def Grensaccountant.schadeloosstellingsverklaring (a : Grensaccountant) (aangekondigd : Dag) (regels : List Grenswaarderegel) (houders : List Nat) : Bool :=
  a.basis.aangewezen && a.basis.voorstelOnderzocht && a.schadeloosstellingRedelijk.isSome && grensRegelsGevolgd regels a.gevolgd .schadeloosstelling &&
    (regels.any (fun r => r.geldtVoor .schadeloosstelling && r.partijen.all fun ps => !houders.isEmpty && houders.all ps.contains) || a.waarderingen.any (·.goed aangekondigd))

/-- Art. 2:333g lid 3: zijn verslag zegt ook iets over de methoden voor de schadeloosstelling. -/
@[artikel "2:333g" 3]
def Grensaccountant.schadeloosstellingsverslag (a : Grensaccountant) : Bool := a.basis.aangewezen && a.oordeelSchadeloosstelling.isSome

/-- Welke delen van het accountantsonderzoek nodig zijn. -/
@[artikel "2:333g" 2, artikel "2:333g" 3, artikel "2:333g" 4]
structure Grensonderzoek where
  /-- Art. 2:328 lid 1, eerste zin: de ruilverhouding. -/
  ruil : Bool
  /-- Art. 2:328 lid 2: het verslag over de ruilverhouding. -/
  ruilverslag : Bool
  /-- Art. 2:333g lid 2 en 3. -/
  schadeloosstelling : Bool
  schadeloosstellingsverslag : Bool
  deriving DecidableEq, Repr

/-- Art. 2:333g lid 4: wat er van het onderzoek bij één vennootschap overblijft. Is er één aandeelhouder, dan vervalt alles; stemmen de aandeelhouders van alle vennootschappen in (art. 2:328 lid 6), dan ook. `aandeelhoudersdeel`: de toelichting
voor de aandeelhouders is nodig; anders zijn er geen mededelingen om in een verslag te beoordelen. `uittreden`: art. 2:333h geldt. -/
@[artikel "2:333g" 2, artikel "2:333g" 3, artikel "2:333g" 4]
def grensOnderzoekNodig (enigeAandeelhouder allenStemmenIn aandeelhoudersdeel uittreden : Bool) : Grensonderzoek :=
  let nodig := !enigeAandeelhouder && !allenStemmenIn
  { ruil := nodig, ruilverslag := nodig && aandeelhoudersdeel, schadeloosstelling := nodig && uittreden, schadeloosstellingsverslag := nodig && uittreden && aandeelhoudersdeel }

/-- Art. 2:328 lid 1 en 2 met 2:333g lid 2 en 3: de accountant deed alles wat nodig is. Ook zijn verklaring over de ruilverhouding volgt de eigen regels die daarvoor gelden. -/
@[artikel "2:333g" 2, artikel "2:333g" 3]
def Grensaccountant.deed (a : Grensaccountant) (o : Grensonderzoek) (aangekondigd : Dag) (regels : List Grenswaarderegel) (houders : List Nat) : Bool :=
  (!o.ruil || (a.basis.ruilverklaring && grensRegelsGevolgd regels a.gevolgd .ruilverhouding)) && (!o.ruilverslag || a.basis.verslag) && (!o.schadeloosstelling || a.schadeloosstellingsverklaring aangekondigd regels houders) && (!o.schadeloosstellingsverslag || a.schadeloosstellingsverslag)

/-- Voor voorbeelden: een accountant die alles deed, met de waarde van de vennootschap zonder de gevolgen van de fusie. -/
def grensAccountant (partij persoon : Nat) : Grensaccountant := { basis := fusieAccountant partij persoon, schadeloosstellingRedelijk := some true, waarderingen := [.waarde true true], gevolgd := [], oordeelSchadeloosstelling := some true }

/-- **Een koers van na de aankondiging telt niet, want daarin zit de fusie al.** Dat geldt ook voor de koers van de dag zelf, en voor een waarde waarin de gevolgen van de fusie meetellen. Is het voorstel later gewijzigd, dan telt nog steeds de eerste aankondiging. Ook "niet redelijk" is een oordeel. -/
theorem art2_333g_lid2_waarde : let d := Datum.nr ⟨2026, 9, 1⟩; let a := grensAccountant 2 72; let goed (a : Grensaccountant) := a.schadeloosstellingsverklaring d [] []; let met (w : Grenswaardering) := goed { a with waarderingen := [w] }
    let ronde (d : Dag) : Titel7Ronde := titel7Voorbeeldronde 1 d
    goed a = true ∧ met (.marktprijs (d - 1)) = true ∧ met (.marktprijs d) = false ∧ met (.waarde false true) = false ∧ met (.waarde true false) = false ∧ goed { a with waarderingen := [] } = false ∧
    goed { a with schadeloosstellingRedelijk := some false } = true ∧ goed { a with schadeloosstellingRedelijk := none } = false ∧
    goed { a with basis := { a.basis with doorBestuurAangewezen := false } } = false ∧ goed { a with basis := { a.basis with voorstelOnderzocht := false } } = false ∧
    grensEersteAankondiging [[ronde (d + 9), ronde d], [ronde (d + 60)]] = some d ∧ grensEersteAankondiging [] = none := by decide +kernel

/-- **Een eigen regel telt alleen voor het onderwerp waar hij over gaat.** Zeggen de statuten hoe een aandeel wordt gewaardeerd, dan moet de accountant dat volgen, en is een beurskoers niet meer nodig. Gaat de regel alleen over de ruilverhouding, dan blijft die koers of waarde wel nodig, en is hij van belang voor
de andere verklaring. Een overeenkomst met één van de twee aandeelhouders is voor de ander niet genoeg. -/
theorem art2_333g_lid2_eigenRegels : let d := Datum.nr ⟨2026, 9, 1⟩; let a := grensAccountant 2 72; let leeg := { a with waarderingen := [] }; let st (o : Grenswaardeonderwerp) : Grenswaarderegel := ⟨o, none⟩; let ov (o : Grenswaardeonderwerp) (ps : List Nat) : Grenswaarderegel := ⟨o, some ps⟩
    let ok (a : Grensaccountant) (r : Grenswaarderegel) := { a with gevolgd := [r] }.schadeloosstellingsverklaring d [r] [9, 10]; let ruil : Grensonderzoek := ⟨true, false, false, false⟩
    ok leeg (st .schadeloosstelling) = true ∧ ok leeg (st .waardeAandelen) = true ∧ ok leeg (st .ruilverhouding) = false ∧ ok a (st .ruilverhouding) = true ∧ ok leeg (ov .schadeloosstelling [9, 10]) = true ∧ ok leeg (ov .schadeloosstelling [9]) = false ∧ ok a (ov .schadeloosstelling [9]) = true ∧
    { leeg with gevolgd := [ov .schadeloosstelling [9]] }.schadeloosstellingsverklaring d [ov .schadeloosstelling [9]] [] = false ∧
    a.schadeloosstellingsverklaring d [st .schadeloosstelling] [9, 10] = false ∧ a.schadeloosstellingsverklaring d [st .waardeAandelen] [9, 10] = false ∧ a.schadeloosstellingsverklaring d [st .ruilverhouding] [9, 10] = true ∧
    a.deed ruil d [st .ruilverhouding] [] = false ∧ a.deed ruil d [st .waardeAandelen] [] = false ∧ a.deed ruil d [st .schadeloosstelling] [] = true ∧ { a with gevolgd := [st .ruilverhouding] }.deed ruil d [st .ruilverhouding] [] = true := by decide +kernel

/-- **Elk deel van het onderzoek kan apart ontbreken.** Met één aandeelhouder, of als alle aandeelhouders instemmen, is er geen onderzoek nodig. -/
theorem art2_333g_lid4_vrij : let d := Datum.nr ⟨2026, 9, 1⟩; let a := grensAccountant 2 72; let alles := grensOnderzoekNodig false false true true; let niets : Grensonderzoek := ⟨false, false, false, false⟩
    alles = ⟨true, true, true, true⟩ ∧ a.deed alles d [] [] = true ∧ { a with oordeelSchadeloosstelling := none }.deed alles d [] [] = false ∧ { a with schadeloosstellingRedelijk := none }.deed alles d [] [] = false ∧
    { a with basis := { a.basis with oordeelMededelingen := none } }.deed alles d [] [] = false ∧ { a with basis := { a.basis with ruilverhoudingRedelijk := none } }.deed alles d [] [] = false ∧
    (∀ d u, grensOnderzoekNodig true false d u = niets) ∧ (∀ d u, grensOnderzoekNodig false true d u = niets) ∧ grensOnderzoekNodig false false true false = ⟨true, true, false, false⟩ ∧ grensOnderzoekNodig false false false true = ⟨true, false, true, false⟩ := by
  decide +kernel

/-! ## Het besluit van de vergadering (art. 2:333gb) -/

/-- Art. 2:333gb lid 2: meer dan "90% van de uitgebrachte stemmen" hoeft niemand te halen. Voor een icbe is dat volgens art. 2:330 lid 1, tweede zin, drie vierden; lid 1 wijkt alleen af van de eerste zin. -/
@[artikel "2:333gb" 2]
def grensPlafond (icbe : Bool) : Titel7Meerderheid := (art2_317_lid6_plafond icbe).getD ⟨9, 10, false⟩

/-- Art. 2:333gb lid 2: eisen de statuten dat er meer dan "90% van het geplaatste kapitaal is vertegenwoordigd", dan is 90% genoeg. -/
@[artikel "2:333gb" 2]
def Titel7Quorum.overDeGrens (q : Titel7Quorum) (s : Stemming) : Titel7Quorum := { q with statutair := q.statutair.map (min · ((9 * s.geplaatst + 9) / 10)) }

/-- Art. 2:333gb lid 2 met 2:317 lid 3: sluiten de statuten wijziging van een bepaling uit, dan zijn "de stemmen van alle stemgerechtigde … aandeelhouders" nodig, en dus ook al het kapitaal. Dan is het genoeg als "90% van het geplaatste kapitaal is vertegenwoordigd". Een eigen meerderheid voor
fusies (art. 2:317 lid 4) gaat voor. -/
@[artikel "2:333gb" 2, artikel "2:317" 3]
def Titel7Besluit.opkomstBijUitsluiting (b : Titel7Besluit) : Bool :=
  b.eigen.meerderheid.isSome || !b.bepalingen.any (fun p => !p.blijftGelden && p.meerderheid.isNone) || decide (9 * b.stemming.geplaatst ≤ 10 * b.stemming.vertegenwoordigd)

/-- Art. 2:333gb: de algemene vergadering besloot goed: altijd "een meerderheid van ten minste twee derden … van de uitgebrachte stemmen", en hooguit 90% als de statuten meer eisen. De rest is als bij een fusie in Nederland (`titel7VergaderingBesloot`). -/
@[artikel "2:333gb" 1, artikel "2:333gb" 2]
def grensVergaderingBesloot (b : Titel7Besluit) (w : Titel7Vergaderweg) (aangekondigd : Option Dag) (icbe zonder226 : Bool) : Bool :=
  let q := b.quorum.overDeGrens b.stemming; let eigen := { b.eigen with quorum := b.eigen.quorum.map (·.overDeGrens b.stemming) }
  { b with instemmingen := titel7Instemmingen zonder226 b.instemmingen, quorum := q, eigen }.inOrde aangekondigd (some (grensPlafond icbe)) && b.opkomstBijUitsluiting && b.stemming.tweeDerden && w.groepen.all (·.akkoord aangekondigd b.op)

/-- **Over de grens is een gewone meerderheid nooit genoeg.** Komt de helft van het kapitaal op, dan is 5 van de 9 stemmen in Nederland genoeg, en over de grens niet: daar zijn er 6 nodig. -/
theorem art2_333gb_lid1_tweeDerden : let d := some (Datum.nr ⟨2026, 9, 1⟩); let b (voor : Nat) : Titel7Besluit := { fusieBvBesluit with stemming := { voor, uitgebracht := 9, vertegenwoordigd := 50, geplaatst := 100 } }
    titel7VergaderingBesloot (b 5) fusieVergaderweg d = true ∧ grensVergaderingBesloot (b 5) fusieVergaderweg d false false = false ∧ grensVergaderingBesloot (b 6) fusieVergaderweg d false false = true := by decide +kernel

/-- **Wie over de grens een besluit haalt, haalt altijd twee derden van de stemmen**, wat de statuten ook zeggen. -/
theorem art2_333gb_lid1_altijd (b : Titel7Besluit) (w : Titel7Vergaderweg) (a : Option Dag) (i z : Bool) (h : grensVergaderingBesloot b w a i z = true) : 2 * b.stemming.uitgebracht ≤ 3 * b.stemming.voor := by
  simp only [grensVergaderingBesloot, Bool.and_eq_true, Stemming.tweeDerden, decide_eq_true_eq] at h
  exact h.1.2.2

/-- **Eén tegenstander met een tiende houdt een fusie over de grens niet tegen**, ook niet als de statuten alle stemmen of al het kapitaal eisen. In Nederland wel. Met 89% lukt het niet. Is het een beleggingsfonds, dan is 75% al genoeg. Eisen de
statuten 90% niet, maar 80%, dan geldt 80%. -/
theorem art2_333gb_lid2_negentig : let d := some (Datum.nr ⟨2026, 9, 1⟩)
    let b (voor er : Nat) (eis : Titel7Meerderheid) (kapitaal : Option Nat) : Titel7Besluit := { fusieBvBesluit with stemming := { voor, uitgebracht := 100, vertegenwoordigd := er, geplaatst := 101 }, alleStemmen := 101, algemeneEis := some eis, quorum := { statutair := kapitaal } }
    let over (b : Titel7Besluit) (icbe : Bool) := grensVergaderingBesloot b fusieVergaderweg d icbe false; let binnen (b : Titel7Besluit) := titel7VergaderingBesloot b fusieVergaderweg d; let alle : Titel7Meerderheid := ⟨1, 1, false⟩
    over (b 90 101 alle none) false = true ∧ binnen (b 90 101 alle none) = false ∧ over (b 89 101 alle none) false = false ∧ over (b 75 101 alle none) true = true ∧ over (b 74 101 alle none) true = false ∧
    over (b 80 101 ⟨4, 5, false⟩ none) false = true ∧ over (b 79 101 ⟨4, 5, false⟩ none) false = false ∧
    over (b 90 91 ⟨2, 3, false⟩ (some 101)) false = true ∧ binnen (b 90 91 ⟨2, 3, false⟩ (some 101)) = false ∧ over (b 90 90 ⟨2, 3, false⟩ (some 101)) false = false ∧ over (b 90 60 ⟨2, 3, false⟩ (some 60)) false = true ∧
    over (b 90 59 ⟨2, 3, false⟩ (some 60)) false = false ∧ over { b 90 91 ⟨2, 3, false⟩ none with eigen := { quorum := some { statutair := some 101 } } } false = true ∧
    over { b 90 101 ⟨2, 3, false⟩ none with bepalingen := [⟨none, false⟩] } false = true ∧ binnen { b 90 101 ⟨2, 3, false⟩ none with bepalingen := [⟨none, false⟩] } = false := by decide +kernel

/-- **Mag een bepaling volgens de statuten nooit worden gewijzigd, dan zijn negen stemmen in een bijna lege zaal niet genoeg.** Ook 90% van het kapitaal moet er zijn. Blijft de bepaling na de fusie gelden, of regelen de statuten het voor fusies anders, dan is een lage opkomst geen bezwaar. -/
theorem art2_333gb_lid2_uitgesloten : let d := some (Datum.nr ⟨2026, 9, 1⟩); let b (voor uit er : Nat) : Titel7Besluit := { fusieBvBesluit with stemming := { voor, uitgebracht := uit, vertegenwoordigd := er, geplaatst := 100 }, alleStemmen := 100, bepalingen := [⟨none, false⟩] }
    let over (b : Titel7Besluit) := grensVergaderingBesloot b fusieVergaderweg d false false
    over (b 9 10 10) = false ∧ over (b 81 90 90) = true ∧ over (b 81 89 89) = false ∧ over (b 80 90 90) = false ∧ over { b 9 10 10 with bepalingen := [⟨none, true⟩] } = true ∧ over { b 9 10 10 with eigen := { meerderheid := some ⟨2, 3, false⟩ } } = true ∧
    over { b 9 10 10 with bepalingen := [⟨some ⟨9, 10, false⟩, false⟩] } = true := by decide +kernel

/-! ## Uittreden (art. 2:333h) -/

/-- Certificaten van aandelen, en bij welk kantoor de aandelen zelf zijn. -/
@[artikel "2:333h" 3]
structure Grenscertificaten where
  kantoor : Nat
  metMedewerking : Bool
  notering : Notering
  deriving DecidableEq, Repr

/-- Wie niet mee wil naar een vennootschap in een andere lidstaat, en geld vraagt. -/
@[artikel "2:333h" 1]
structure Grensuittreder where
  houder : Nat
  /-- De vennootschap waarin hij de aandelen heeft, met hun soort en aanduiding, en hoeveel. -/
  vennootschap : Nat
  soort : Titel7Aandeelsoort
  aanduiding : String
  aantal : Nat
  /-- Lid 3: hij heeft er certificaten van. `none`: hij is zelf aandeelhouder. -/
  certificaten : Option Grenscertificaten
  stemdeTegen : Bool
  /-- De vennootschap aan wie hij het verzoek deed, en wanneer. `none`: hij vroeg (nog) niets. -/
  aan : Nat
  gevraagdOp : Option Dag
  /-- Wat hem is betaald. -/
  betaald : Nat
  deriving DecidableEq, Repr

/-- Lid 3: op wiens naam de aandelen staan: die van hemzelf, of die van het administratiekantoor. -/
@[artikel "2:333h" 3]
def Grensuittreder.opNaamVan (u : Grensuittreder) : Nat := (u.certificaten.map (·.kantoor)).getD u.houder

/-- Art. 2:333h lid 2: dit zijn "De aandelen waarop het verzoek betrekking heeft". -/
@[artikel "2:333h" 2]
def Grensuittreder.betreft (u : Grensuittreder) (b : Belang) : Bool := u.opNaamVan == b.houder && u.vennootschap == b.van && u.soort == b.titel7Soort && u.aanduiding == b.aanduiding

/-- Art. 2:333h lid 1 en 3: hij kan schadeloosstelling vragen: hij stemde tegen het voorstel, of voor zijn aandelen kan niemand stemmen (`zonderStem`, of stemrechtloos). Met aandeelhouders staan gelijk wie certificaten heeft "als bedoeld in artikel 118a": van een nv, met haar
medewerking uitgegeven en genoteerd. `nv`: de vennootschap is een nv. `tegenstemmen`: er zijn stemmen tegen uitgebracht; anders kan hij niet hebben tegengestemd. -/
@[artikel "2:333h" 1, artikel "2:333h" 3]
def Grensuittreder.kan (u : Grensuittreder) (nv tegenstemmen zonderStem : Bool) : Bool :=
  u.certificaten.all (fun c => nv && art2_118a_volmacht c.metMedewerking true c.notering none false {}) && (u.soort == .stemrechtloos || zonderStem || (u.stemdeTegen && tegenstemmen))

/-- Art. 2:333h lid 1: hij vroeg het goed: aan de vennootschap waarin hij de aandelen heeft, en "binnen een maand na de datum van het besluit". -/
@[artikel "2:333h" 1]
def Grensuittreder.geldig (u : Grensuittreder) (nv tegenstemmen zonderStem : Bool) (besluitOp : Dag) : Bool := u.kan nv tegenstemmen zonderStem && u.aan == u.vennootschap && binnenTermijn besluitOp (.maanden 1) u.gevraagdOp

/-- Art. 2:333h lid 2: zijn aandelen "vervallen op het moment dat de fusie van kracht wordt". -/
@[artikel "2:333h" 2]
def Grensuittreder.vervalt (u : Grensuittreder) (nv tegenstemmen zonderStem : Bool) (besluitOp vanKracht : Dag) : Bool := u.geldig nv tegenstemmen zonderStem besluitOp && u.gevraagdOp.any (· < vanKracht)

/-- Art. 2:333h lid 1: de maand voor een verzoek is op dag `op` voorbij. -/
@[artikel "2:333h" 1]
def grensUittreedmaandVoorbij (besluitOp op : Dag) : Bool := (AlgemeneTermijnenwet.einddag besluitOp (.maanden 1)).any (· < op)

/-- Voor voorbeelden: persoon 9 stemde met 10 gewone aandelen in vennootschap 2 tegen. -/
def grensUittreder (gevraagdOp : Option Dag) : Grensuittreder := { houder := 9, vennootschap := 2, soort := .gewoon, aanduiding := "", aantal := 10, certificaten := none, stemdeTegen := true, aan := 2, gevraagdOp, betaald := 0 }

/-- **Over de grens kan elke tegenstemmer eruit, in Nederland niet.** In Nederland heeft een houder van gewone aandelen dat recht nooit, ook niet bij een nv. Wie voor stemde of wegbleef, kan het niet; wie geen stem heeft, altijd. -/
theorem art2_333h_lid1_wie : let u := grensUittreder none; let c (m : Bool) (n : Notering) : Grensuittreder := { u with certificaten := some ⟨7, m, n⟩ }
    u.kan false true false = true ∧ Titel7Aandeelsoort.gewoon.kanUittreden .naamlozeVennootschap true = false ∧ { u with stemdeTegen := false }.kan false true false = false ∧ { u with stemdeTegen := false }.kan true false true = true ∧ { u with stemdeTegen := false, soort := .stemrechtloos }.kan false false false = true ∧
    { u with soort := .winstrechtloos }.kan false true false = true ∧ { u with soort := .winstrechtloos, stemdeTegen := false }.kan false true false = false ∧ u.kan false false false = false ∧
    (c true .gereglementeerdeMarkt).kan true true false = true ∧ (c false .gereglementeerdeMarkt).kan true true false = false ∧ (c true .geen).kan true true false = false ∧ (c true .gereglementeerdeMarkt).kan false true false = false ∧
    (c true .gereglementeerdeMarkt).opNaamVan = 7 ∧ u.opNaamVan = 9 := by decide

/-- **De maand begint met het besluit, niet met een brief van de vennootschap** zoals in art. 2:330a. Na een besluit op 2 oktober 2026 kan het tot en met maandag 2 november. Na 31 januari 2028 is 29 februari de laatste dag. Het verzoek gaat naar de
eigen vennootschap. -/
theorem art2_333h_lid1_maand : let b := Datum.nr ⟨2026, 10, 2⟩; let e := Datum.nr ⟨2026, 11, 2⟩; let j := Datum.nr ⟨2028, 1, 31⟩; let ok (b g : Dag) := (grensUittreder (some g)).geldig false true false b
    ok b e = true ∧ ok b (e + 1) = false ∧ ok b b = true ∧ ok b (b - 1) = false ∧ ok j (Datum.nr ⟨2028, 2, 29⟩) = true ∧ ok j (Datum.nr ⟨2028, 3, 1⟩) = false ∧ { grensUittreder (some e) with aan := 1 }.geldig false true false b = false ∧
    (grensUittreder none).geldig false true false b = false ∧ grensUittreedmaandVoorbij b e = false ∧ grensUittreedmaandVoorbij b (e + 1) = true ∧
    (grensUittreder (some e)).vervalt false true false b (e + 1) = true ∧ (grensUittreder (some e)).vervalt false true false b e = false := by decide +kernel

/-- Art. 2:333h lid 1: kan iemand schadeloosstelling vragen, dan geeft de vennootschap "een elektronisch adres op waarop dit verzoek kan worden ontvangen". -/
@[artikel "2:333h" 1]
def grensAdresInOrde (uittreden : Bool) (elektronischAdres : Option String) : Bool := !uittreden || elektronischAdres.any (· != "")

/-- **Een postbus is niet genoeg.** Zonder elektronisch adres is de vennootschap in gebreke, behalve als niemand kan uittreden. -/
theorem art2_333h_lid1_adres : grensAdresInOrde true none = false ∧ grensAdresInOrde true (some "") = false ∧ grensAdresInOrde true (some "fusie@voorbeeld.nl") = true ∧ grensAdresInOrde false none = true := by decide

/-- Wat onafhankelijke deskundigen over aandelen van één soort bepalen: een bedrag per aandeel (lid 4, `α` is `Nat`) of een ruilverhouding (lid 6, `α` is `Nat × Nat`). -/
@[artikel "2:333h" 4, artikel "2:333h" 6]
structure Grensdeskundigenbepaling (α : Type) where
  vennootschap : Nat
  soort : Titel7Aandeelsoort
  aanduiding : String
  verzoeker : Nat
  verzochtOp : Dag
  /-- De voorzitter van deze kamer benoemde de deskundigen. `none`: niemand. -/
  doorVoorzitterVan : Option WetOpDeRechterlijkeOrganisatie.Kamer
  /-- Per deskundige of hij onafhankelijk is. -/
  onafhankelijk : List Bool
  /-- Wie in het geding zijn opgeroepen. -/
  opgeroepen : List Nat
  /-- De eigen regels uit statuten of overeenkomst waaraan zij zich hielden. -/
  gevolgd : List Grenswaarderegel
  /-- Lid 6, bij een aandeelhouder van de vennootschap die de aandelen toekent: van welke verdwijnende aandelen de verhouding wordt bepaald (vennootschap, soort en aanduiding). `none`: van de eigen aandelen. -/
  ruilVan : Option (Nat × Titel7Aandeelsoort × String)
  /-- `none`: nog niet beslist. -/
  uitkomst : Option α
  deriving DecidableEq, Repr

/-- Art. 2:333h lid 4 en 6: het verzoek is gedaan "binnen een maand na de datum van het besluit". -/
@[artikel "2:333h" 4, artikel "2:333h" 6]
def Grensdeskundigenbepaling.opTijd {α : Type} (x : Grensdeskundigenbepaling α) (besluitOp : Dag) : Bool := binnenTermijn besluitOp (.maanden 1) (some x.verzochtOp)

/-- Art. 2:333h lid 4 en 6: de uitkomst van de deskundigen: zij zijn onafhankelijk en benoemd door "de voorzitter van de ondernemingskamer", hielden zich aan de eigen regels die tussen de vennootschap en de verzoeker voor dit onderwerp gelden (`regels`), en iedereen die moest, is opgeroepen (`moet`). -/
@[artikel "2:333h" 4, artikel "2:333h" 6]
def Grensdeskundigenbepaling.bepaald {α : Type} (x : Grensdeskundigenbepaling α) (o : Grenswaardeonderwerp) (regels : List Grenswaarderegel) (moet : List Nat) : Option α :=
  if x.doorVoorzitterVan == some .ondernemingskamer && !x.onafhankelijk.isEmpty && x.onafhankelijk.all id && grensRegelsGevolgd (regels.filter fun r => r.partijen.all (·.contains x.verzoeker)) x.gevolgd o && moet.all x.opgeroepen.contains then x.uitkomst else none

/-- Art. 2:333h lid 5 en 7: de bepaling bindt deze houder: hij heeft aandelen "van dezelfde soort of aanduiding", en als het bericht op een overeenkomst berust, is hij daar partij bij. -/
@[artikel "2:333h" 5, artikel "2:333h" 7]
def Grensdeskundigenbepaling.bindt {α : Type} (x : Grensdeskundigenbepaling α) (houder vennootschap : Nat) (soort : Titel7Aandeelsoort) (aanduiding : String) : Bool :=
  x.vennootschap == vennootschap && x.soort == soort && x.aanduiding == aanduiding && x.gevolgd.all fun r => r.partijen.all (·.contains houder)

/-- Art. 2:333h lid 4 en 5: de schadeloosstelling per aandeel voor wie eruit stapt: het voorgestelde bedrag, of wat de deskundigen daarboven bepaalden, ook op verzoek van een ander. `verzoekers`: wie een geldig verzoek van lid 1 deed; alleen zij
kunnen deskundigen vragen. `none`: er is geen voorstel, of de deskundigen beslisten nog niet. -/
@[artikel "2:333h" 4, artikel "2:333h" 5]
def Grensuittreder.perAandeel (u : Grensuittreder) (voorgesteld : Option Nat) (xs : List (Grensdeskundigenbepaling Nat)) (verzoekers : List Nat) (besluitOp : Dag) (regels : List Grenswaarderegel) (moet : List Nat) : Option Nat :=
  (xs.filter fun x => verzoekers.contains x.verzoeker && x.opTijd besluitOp && x.bindt u.houder u.vennootschap u.soort u.aanduiding).foldr (fun x m => m.bind fun m => (x.bepaald .schadeloosstelling regels moet).map (max m)) voorgesteld

/-- Art. 2:333h lid 6: wie om een nieuwe ruilverhouding kan vragen: een aandeelhouder die geen verzoek van lid 1 kon doen, of het niet deed. -/
@[artikel "2:333h" 6]
def grensRuilverzoekKan (houders verzoekers : List Nat) (wie : Nat) : Bool := houders.contains wie && !verzoekers.contains wie

/-- Aan welke kant van de ruilverhouding iemand zit. -/
@[artikel "2:333h" 6]
inductive Grensruilkant where
  /-- Hij heeft aandelen in een verdwijnende vennootschap en krijgt er nieuwe voor. -/
  | verdwijnend
  /-- Hij heeft aandelen in de vennootschap die de nieuwe aandelen toekent. -/
  | toekennend
  deriving DecidableEq, Repr

/-- Art. 2:333h lid 6, tweede zin: verhouding `n` is voor iemand aan deze kant ten minste zo goed als `v`. Een verhouding is zoveel nieuwe aandelen voor zoveel oude: wie ze krijgt, wil er meer; wie ze ziet bijkomen, minder. -/
@[artikel "2:333h" 6]
def grensNietNadelig (kant : Grensruilkant) (v n : Nat × Nat) : Bool := decide (0 < n.1 ∧ 0 < n.2) && match kant with
  | .verdwijnend => decide (v.1 * n.2 ≤ n.1 * v.2)
  | .toekennend => decide (n.1 * v.2 ≤ v.1 * n.2)

/-- Art. 2:333h lid 6 en 7: de ruilverhouding waar een houder recht op heeft: die van het voorstel, of de betere die de deskundigen bepaalden. Zolang zij niet beslisten, blijft die van het voorstel staan. `ruilVan`: zie `Grensdeskundigenbepaling.ruilVan`. -/
@[artikel "2:333h" 6, artikel "2:333h" 7]
def grensRuilverhouding (kant : Grensruilkant) (voorstel : Nat × Nat) (xs : List (Grensdeskundigenbepaling (Nat × Nat))) (houders verzoekers : List Nat) (besluitOp : Dag) (regels : List Grenswaarderegel) (moet : List Nat) (houder vennootschap : Nat) (soort : Titel7Aandeelsoort) (aanduiding : String)
    (ruilVan : Option (Nat × Titel7Aandeelsoort × String)) : Nat × Nat :=
  if verzoekers.contains houder then voorstel
  else (xs.filter fun x => x.ruilVan == ruilVan && grensRuilverzoekKan houders verzoekers x.verzoeker && x.opTijd besluitOp && x.bindt houder vennootschap soort aanduiding).foldr
    (fun x v => (x.bepaald .ruilverhouding regels moet).elim v fun n => if grensNietNadelig kant v n then n else v) voorstel

/-- Art. 2:333h lid 7, laatste zin: de aandeelhouder van een verdwijnende vennootschap "wordt … gecompenseerd door bijbetaling van een bedrag in geld": het verschil tussen de twee verhoudingen, maal de waarde van een nieuw aandeel. Hoe het verschil in geld wordt omgerekend, zegt het lid
niet. -/
@[artikel "2:333h" 7]
def grensBijbetaling (aantal waardeNieuwAandeel : Nat) (voorstel bepaald : Nat × Nat) : Nat := (aantal * bepaald.1 * voorstel.2 - aantal * voorstel.1 * bepaald.2) * waardeNieuwAandeel / (voorstel.2 * bepaald.2)

/-- Art. 2:333h lid 7, laatste zin, voor een aandeelhouder van de vennootschap die de aandelen toekent: wat zijn `aantal` aandelen meer waard waren geweest als er volgens de bepaalde verhouding minder nieuwe aandelen waren gekomen. `waarde`: van één aandeel na de fusie volgens het voorstel;
`eigen`: alle aandelen die er in die vennootschap al waren; `oud`: de verdwijnende aandelen die worden geruild. -/
@[artikel "2:333h" 7]
def grensVerwatering (aantal waarde eigen oud : Nat) (voorstel bepaald : Nat × Nat) : Nat :=
  aantal * waarde * oud * (voorstel.1 * bepaald.2 - bepaald.1 * voorstel.2) / (eigen * voorstel.2 * bepaald.2 + oud * bepaald.1 * voorstel.2)

-- Art. 2:333h lid 4 en 6: "De artikelen 351 en 352 zijn van toepassing": de deskundigen hebben dezelfde bevoegdheden als onderzoekers bij een enquête.
attribute [artikel "2:333h" 4, artikel "2:333h" 6]
  art2_351_lid1_inzage art2_351_lid1_inlichtingsplicht art2_351_lid2_machtiging art2_351_lid2_inlichtingen art2_351_lid3_toegestaan
  art2_351_lid4_hoor art2_351_lid4_geheim art2_351_lid5_uitsluitingVervalt art2_352_lid1_bevelen art2_352_lid2_last art2_352_lid2_binnentreden

/-- Voor voorbeelden: persoon 9 vroeg op 2 november 2026 om deskundigen, en die bepaalden dit. -/
def grensBepaling {α : Type} (uitkomst : Option α) : Grensdeskundigenbepaling α :=
  { vennootschap := 2, soort := .gewoon, aanduiding := "", verzoeker := 9, verzochtOp := Datum.nr ⟨2026, 11, 2⟩, doorVoorzitterVan := some .ondernemingskamer, onafhankelijk := [true], opgeroepen := [1, 2], gevolgd := [], ruilVan := none, uitkomst }

/-- **Vraagt één uittreder om deskundigen, dan krijgen alle uittreders met zulke aandelen het hogere bedrag**, behalve als het op een overeenkomst berust waar zij geen partij bij zijn. Zolang de deskundigen niet beslisten, staat het bedrag voor
niemand vast. Lager kan het niet worden. Wie geen schadeloosstelling vroeg, kan hier ook geen deskundigen vragen. -/
theorem art2_333h_lid4_5_deskundigen : let b := Datum.nr ⟨2026, 10, 2⟩; let u := grensUittreder (some b); let ander := { u with houder := 10 }; let x := grensBepaling (some 120); let ov : Grenswaarderegel := ⟨.schadeloosstelling, some [9]⟩
    let krijgt (u : Grensuittreder) (x : Grensdeskundigenbepaling Nat) := u.perAandeel (some 100) [x] [9, 10] b [] [1, 2]
    krijgt u x = some 120 ∧ krijgt ander x = some 120 ∧ u.perAandeel (some 100) [] [9, 10] b [] [1, 2] = some 100 ∧ krijgt ander { x with gevolgd := [ov] } = some 100 ∧ krijgt u { x with gevolgd := [ov] } = some 120 ∧
    krijgt ander { x with gevolgd := [⟨.schadeloosstelling, none⟩] } = some 120 ∧ krijgt ander { x with uitkomst := none } = none ∧ krijgt u (grensBepaling (some 80)) = some 100 ∧ krijgt { ander with aanduiding := "B" } x = some 100 ∧
    krijgt { ander with soort := .stemrechtloos } x = some 100 ∧ u.perAandeel (some 100) [x] [10] b [] [1, 2] = some 100 ∧ krijgt u { x with verzochtOp := x.verzochtOp + 1 } = some 100 ∧ u.perAandeel none [x] [9] b [] [1, 2] = none := by decide +kernel

/-- **De deskundigen komen van de voorzitter van de ondernemingskamer, en beide vennootschappen worden gehoord.** Ook moeten zij onafhankelijk zijn en zich houden aan de regels van de statuten, of van de overeenkomst met de verzoeker, als die over hun onderwerp gaan. -/
theorem art2_333h_lid4_eisen : let x := grensBepaling (some 120); let o := Grenswaardeonderwerp.schadeloosstelling; let st (o : Grenswaardeonderwerp) : Grenswaarderegel := ⟨o, none⟩; let ov (n : Nat) : Grenswaarderegel := ⟨o, some [n]⟩; let met (r : Grenswaarderegel) := x.bepaald o [r] [1, 2]
    x.bepaald o [] [1, 2] = some 120 ∧ { x with doorVoorzitterVan := none }.bepaald o [] [1, 2] = none ∧ { x with onafhankelijk := [] }.bepaald o [] [1, 2] = none ∧ { x with onafhankelijk := [true, false] }.bepaald o [] [1, 2] = none ∧
    { x with opgeroepen := [1] }.bepaald o [] [1, 2] = none ∧ { x with opgeroepen := [2] }.bepaald o [] [1, 2] = none ∧ met (st o) = none ∧ met (st .waardeAandelen) = none ∧ met (st .ruilverhouding) = some 120 ∧ met (ov 9) = none ∧ met (ov 10) = some 120 ∧
    { x with gevolgd := [st o] }.bepaald o [st o] [1, 2] = some 120 := by decide

/-- **Wie blijft, kan een betere ruilverhouding vragen, en alle blijvers met zulke aandelen profiteren mee. Wie geld vroeg, niet.** Zes nieuwe voor vijf oude in plaats van één voor één levert bij 10 aandelen van 100 euro 200 euro op. Een slechtere uitkomst telt niet. -/
theorem art2_333h_lid6_7_ruil : let b := Datum.nr ⟨2026, 10, 2⟩; let x := grensBepaling (some (6, 5)); let ov : Grenswaarderegel := ⟨.ruilverhouding, some [9]⟩
    let krijgt (x : Grensdeskundigenbepaling (Nat × Nat)) (verzoekers : List Nat) (wie : Nat) := grensRuilverhouding .verdwijnend (1, 1) [x] [9, 10, 11] verzoekers b [] [1, 2] wie 2 .gewoon "" none
    krijgt x [11] 9 = (6, 5) ∧ krijgt x [11] 10 = (6, 5) ∧ krijgt x [11] 11 = (1, 1) ∧ krijgt x [9] 10 = (1, 1) ∧ krijgt { x with verzoeker := 99 } [] 9 = (1, 1) ∧ krijgt { x with uitkomst := some (4, 5) } [] 9 = (1, 1) ∧
    krijgt { x with uitkomst := none } [] 9 = (1, 1) ∧ krijgt { x with gevolgd := [ov] } [] 10 = (1, 1) ∧ krijgt { x with gevolgd := [ov] } [] 9 = (6, 5) ∧ krijgt { x with verzochtOp := x.verzochtOp + 1 } [] 9 = (1, 1) ∧
    krijgt { x with opgeroepen := [2] } [] 9 = (1, 1) ∧ grensRuilverhouding .verdwijnend (1, 1) [x] [9, 10] [] b [] [1, 2] 10 2 .stemrechtloos "" none = (1, 1) ∧ krijgt { x with ruilVan := some (2, .gewoon, "") } [] 9 = (1, 1) ∧
    grensRuilverhouding .verdwijnend (1, 1) [x] [9] [] b [⟨.ruilverhouding, none⟩] [1, 2] 9 2 .gewoon "" none = (1, 1) ∧ grensBijbetaling 10 100 (1, 1) (6, 5) = 200 ∧ grensBijbetaling 10 100 (1, 1) (1, 1) = 0 := by decide +kernel

/-- **Wat de een te weinig krijgt, krijgt de ander te veel.** Voor een aandeelhouder van de vennootschap die de aandelen geeft, is één nieuw aandeel voor twee oude beter dan één voor één, en zes voor vijf slechter. Zijn er 100 eigen en 100 oude aandelen, en is een aandeel na de fusie 15 waard, dan was het bij de
betere verhouding 20 waard geweest: voor 10 aandelen 50 euro. -/
theorem art2_333h_lid6_7_anderekant : let b := Datum.nr ⟨2026, 10, 2⟩; let krijgt (kant : Grensruilkant) (n : Nat × Nat) := grensRuilverhouding kant (1, 1) [grensBepaling (some n)] [9] [] b [] [1, 2] 9 2 .gewoon "" none
    krijgt .toekennend (1, 2) = (1, 2) ∧ krijgt .verdwijnend (1, 2) = (1, 1) ∧ krijgt .toekennend (6, 5) = (1, 1) ∧ krijgt .verdwijnend (6, 5) = (6, 5) ∧ krijgt .toekennend (0, 1) = (1, 1) ∧ krijgt .toekennend (1, 0) = (1, 1) ∧
    grensVerwatering 10 15 100 100 (1, 1) (1, 2) = 50 ∧ grensVerwatering 10 15 100 100 (1, 1) (1, 1) = 0 ∧ grensVerwatering 10 15 100 100 (1, 1) (6, 5) = 0 ∧ grensVerwatering 10 15 300 100 (1, 1) (1, 2) = 21 := by decide +kernel

/-- **Het verzoek maakt het nooit slechter, aan welke kant iemand ook zit.** Wat de deskundigen ook bepalen, de verhouding is voor hem ten minste zo goed als die van het voorstel. -/
theorem art2_333h_lid6_nooitNadelig (kant : Grensruilkant) (v : Nat × Nat) (hn : 0 < v.1) (hv : 0 < v.2) (x : Grensdeskundigenbepaling (Nat × Nat)) (hs ws : List Nat) (b : Dag) (rs : List Grenswaarderegel) (moet : List Nat) (h n : Nat) (s : Titel7Aandeelsoort) (a : String) (g : Option (Nat × Titel7Aandeelsoort × String)) :
    grensNietNadelig kant v (grensRuilverhouding kant v [x] hs ws b rs moet h n s a g) = true := by
  have hzelf : grensNietNadelig kant v v = true := by cases kant <;> simp [grensNietNadelig, hn, hv]
  unfold grensRuilverhouding
  split
  · exact hzelf
  · simp only [List.filter_cons, List.filter_nil]
    split
    · simp only [List.foldr_cons, List.foldr_nil]
      cases x.bepaald .ruilverhouding rs moet with
      | none => exact hzelf
      | some n =>
        show grensNietNadelig kant v (if grensNietNadelig kant v n then n else v) = true
        split <;> assumption
    · exact hzelf

/-! ## Verzet (art. 2:333ha) -/

/-- Art. 2:333ha lid 1: het verzet kan "tot drie maanden nadat alle te fuseren vennootschappen" hebben aangekondigd: het argument `maanden` van `Titel7Verzet.tijdig` en de regels die daarmee rekenen. -/
@[artikel "2:333ha" 1]
def grensVerzetmaanden : Nat := 3

/-- Art. 2:333ha lid 2: een toegekende waarborg geldt op dag `op`: pas als "de fusie van kracht wordt". `vanKracht`: `none` zolang dat niet vaststaat. -/
@[artikel "2:333ha" 2]
def grensWaarborgGeldt (toegekend : Bool) (vanKracht : Option Dag) (op : Dag) : Bool := toegekend && vanKracht.any (· ≤ op)

/-- Art. 2:333ha lid 3, eerste zin: de verklaring van de notaris mag wat het verzet betreft op dag `op` worden afgegeven: "zodra het verzet is ingetrokken of de opheffing van het verzet uitvoerbaar is". -/
@[artikel "2:333ha" 3]
def grensVerzetVoorbij (aangekondigd : Option Dag) (verzetten : List Titel7Verzet) (op : Dag) : Bool := (titel7VerzetVoorbij aangekondigd verzetten grensVerzetmaanden).any (· ≤ op)

/-- Art. 2:333ha lid 3, tweede zin: is de verklaring al afgegeven, dan kan de rechter "op een ingesteld rechtsmiddel" een waarborg en een dwangsom opleggen. In art. 2:316 lid 5 gaat het om de akte. Uitkomst: (bevel kan, dwangsom kan). -/
@[artikel "2:333ha" 3]
def grensWaarborgNaVerklaring (verklaringAfgegeven rechtsmiddelIngesteld : Bool) : Bool × Bool := titel7WaarborgNaAkte verklaringAfgegeven rechtsmiddelIngesteld

/-- **Een schuldeiser heeft over de grens drie maanden, in Nederland één.** Na een aankondiging op 1 september 2026 kan hij in Nederland tot en met 1 oktober in verzet, en over de grens tot en met 1 december. Na 30 november 2027 is 29 februari
2028 de laatste dag. -/
theorem art2_333ha_lid1_drieMaanden : let a := Datum.nr ⟨2026, 9, 1⟩; let v (d : Dag) : Titel7Verzet := { ingediend := d }; let n := Datum.nr ⟨2027, 11, 30⟩
    (v (Datum.nr ⟨2026, 10, 1⟩)).tijdig (some a) = true ∧ (v (Datum.nr ⟨2026, 10, 2⟩)).tijdig (some a) = false ∧ (v (Datum.nr ⟨2026, 12, 1⟩)).tijdig (some a) grensVerzetmaanden = true ∧
    (v (Datum.nr ⟨2026, 12, 2⟩)).tijdig (some a) grensVerzetmaanden = false ∧ (v (Datum.nr ⟨2028, 2, 29⟩)).tijdig (some n) grensVerzetmaanden = true ∧ (v (Datum.nr ⟨2028, 3, 1⟩)).tijdig (some n) grensVerzetmaanden = false := by decide +kernel

/-- **De notaris hoeft de drie maanden niet af te wachten, maar lopend verzet wel.** Verzet uit de derde maand zou in Nederland te laat zijn en niets tegenhouden. Een waarborg werkt pas als de fusie er is. -/
theorem art2_333ha_lid2_3 : let a := Datum.nr ⟨2026, 9, 1⟩; let nov := Datum.nr ⟨2026, 11, 20⟩; let v (s : Titel7Verzetstand) : List Titel7Verzet := [{ ingediend := nov, stand := s }]
    grensVerzetVoorbij (some a) [] nov = true ∧ grensVerzetVoorbij (some a) (v .loopt) (nov + 5) = false ∧ (titel7VerzetVoorbij (some a) (v .loopt)).any (· ≤ nov + 5) = true ∧
    grensVerzetVoorbij (some a) (v (.ingetrokken (nov + 5))) (nov + 5) = true ∧ grensVerzetVoorbij (some a) (v (.opgeheven (nov + 6))) (nov + 5) = false ∧
    grensWaarborgGeldt true none nov = false ∧ grensWaarborgGeldt true (some (nov + 1)) nov = false ∧ grensWaarborgGeldt true (some nov) nov = true ∧ grensWaarborgGeldt false (some nov) nov = false ∧
    grensWaarborgNaVerklaring true true = (true, true) ∧ grensWaarborgNaVerklaring false true = (false, false) ∧ grensWaarborgNaVerklaring true false = (false, false) := by decide +kernel

/-! ## Geen vernietiging (art. 2:333l) -/

/-- Art. 2:333l met 2:323: de rechter kan de vordering tot vernietiging toewijzen. Over de grens kan dat nooit: "De nietigheid of vernietiging van een fusie op grond van deze afdeling kan niet worden uitgesproken." -/
@[artikel "2:333l"]
def grensVernietigbaar (overDeGrens : Bool) (v : Titel7Vernietigingsvordering) (t : Titel7Totstandkoming) : Bool := !overDeGrens && v.toewijsbaar t

/-- Art. 2:333l, tweede zin: ook de andere gevolgen van art. 2:323 gelden niet, zoals de schadevergoeding van lid 5. Uitkomst: wat de rechter volgens dat lid kan toewijzen. Een andere grondslag voor schadevergoeding blijft bestaan. -/
@[artikel "2:333l"]
def grensSchadevergoeding323 (overDeGrens : Bool) (v : Titel7Vernietigingsvordering) (t : Titel7Totstandkoming) (schade : Nat) : Nat := if overDeGrens then 0 else titel7Schadevergoeding v t schade

/-- **Dezelfde fout maakt een fusie in Nederland vernietigbaar en over de grens niet.** Een partij had surseance, een aandeelhouder vordert op tijd: binnen Nederland kan de rechter vernietigen, of bij afwijzing schade toekennen. Over de grens kan
hij geen van beide op grond van art. 2:323. -/
theorem art2_333l_nooit : let d := Datum.nr ⟨2026, 10, 5⟩
    let v : Titel7Vernietigingsvordering := { verzuimen := [{ grond := .insolventie }], eiser := .aandeelhouder, rechterWoonplaats := true, tegenRechtspersoon := true, ingesteldOp := d, akteNeergelegd := [some d] }
    grensVernietigbaar false v titel7Gebrekkig = true ∧ grensVernietigbaar true v titel7Gebrekkig = false ∧ grensSchadevergoeding323 false { v with uitspraak := .afgewezen } titel7Gebrekkig 50 = 50 ∧
    grensSchadevergoeding323 true { v with uitspraak := .afgewezen } titel7Gebrekkig 50 = 0 ∧ ∀ v t, grensVernietigbaar true v t = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun _ _ => rfl⟩

end Wetgeving.BurgerlijkWetboek
