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
- Art. 2:333f lid 2 onder a–e en g, 2:333d onder f en 2:333g lid 2 en 3: deze gaan over de schadeloosstelling "bij toepassing van artikel 333h" en zijn alleen nodig als dat artikel geldt. Andere lezing: ook anders, en dan staat er dat er geen
  schadeloosstelling is.
- Art. 2:333f lid 3 en 8 tegenover art. 2:313 lid 4: stemmen alle aandeelhouders in, dan vervalt alleen hun eigen deel. De toelichting voor de werknemers blijft, want lid 8 zegt precies wanneer er geen toelichting nodig is.
  Andere lezing: art. 2:313 lid 4 blijft ernaast gelden, en dan raken de werknemers hun deel kwijt door een afspraak van de aandeelhouders.
- Art. 2:333f lid 4 onder a en c: maatregelen hoeven er alleen in als die er zijn ("in voorkomend geval"), en de invloed op dochtermaatschappijen alleen als er dochters zijn. Andere lezing: de toelichting zegt dan dat het er niet is.
- Art. 2:333gb lid 2: de twee grenzen gelden elk voor zich: eisen de statuten meer dan 90% van de stemmen, dan is 90% genoeg, en eisen zij meer dan 90% van het kapitaal, dan is 90% genoeg. Andere lezing: door "of" is het halen van een van
  beide grenzen altijd genoeg, ook als de statuten allebei eisen.
- Art. 2:333h lid 1: een verzoek van voor het besluit telt niet; de maand begint met "de datum van het besluit". Andere lezing: de maand is alleen een laatste dag.
- Art. 2:333h lid 4: de schadeloosstelling is "aanvullend": de deskundigen kunnen haar hoger maken, niet lager. Andere lezing: lid 5 zegt dat zij de hoogte bepalen, en lid 4 mist het verbod van lid 6, dus lager kan ook.
- Art. 2:333h lid 6 en 7: een bepaling die slechter is dan het voorstel verandert niets, voor niemand. Andere lezing: alleen "de verzoekende aandeelhouder" is beschermd.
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
  deriving DecidableEq, Repr

/-- Art. 2:333e lid 1: deze opmerking telt: van iemand aan wie de kennisgeving is gericht, en op tijd. -/
@[artikel "2:333e" 1]
def Grensopmerking.telt (o : Grensopmerking) (heeftOndernemingsraad : Bool) (besluitOp : Dag) : Bool := (grensGeadresseerden heeftOndernemingsraad).contains o.van && (grensOpmerkingenTot besluitOp).any (o.ontvangenOp ≤ ·)

/-- Art. 2:333e lid 1, tweede zin: elke opmerking die telt, is "onmiddellijk na ontvangst neergelegd". -/
@[artikel "2:333e" 1]
def grensOpmerkingenNeergelegd (os : List Grensopmerking) (heeftOndernemingsraad : Bool) (besluitOp : Dag) : Bool := os.all fun o => !o.telt heeftOndernemingsraad besluitOp || o.neergelegdOp == some o.ontvangenOp

/-- Art. 2:333e lid 1, derde zin: wie een opmerking mag inzien: "De tweede tot en met de vijfde zin van lid 2 van artikel 314 zijn van overeenkomstige toepassing". `kring` en `langer`: zie `Titel7Inzager.mag`. Het afschrift volgt dan uit
`Titel7Inzager.afschrift`. -/
@[artikel "2:333e" 1]
def Grensopmerking.inzage (o : Grensopmerking) (wie : Titel7Inzager) (kring : List Titel7Inzager) (langer : Bool) (vanKracht : Option Dag) (op : Dag) : Bool := o.neergelegdOp.any fun d => wie.mag kring d langer vanKracht op

/-- **Een opmerking van een schuldeiser mag de aandeelhouder lezen, maar een andere schuldeiser niet.** Na de fusie kan dat bij de verkrijger nog zes maanden. Een opmerking die te laat kwam, hoeft er niet te liggen. -/
theorem art2_333e_lid1_opmerking : let tot := Datum.nr ⟨2026, 9, 25⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let o : Grensopmerking := ⟨.schuldeisers, tot, some tot⟩; let v := Datum.nr ⟨2026, 11, 1⟩
    o.inzage .lidOfAandeelhouder [] false none twee = true ∧ o.inzage .ander [] false none twee = false ∧ o.inzage .lidOfAandeelhouder [] false (some v) v = false ∧ o.inzage .lidOfAandeelhouder [] true (some v) v = true ∧
    o.inzage .lidOfAandeelhouder [] true (some v) (Datum.nr ⟨2027, 4, 30⟩) = true ∧ o.inzage .lidOfAandeelhouder [] true (some v) (Datum.nr ⟨2027, 5, 1⟩) = false ∧
    grensOpmerkingenNeergelegd [o] true twee = true ∧ grensOpmerkingenNeergelegd [{ o with neergelegdOp := none }] true twee = false ∧ grensOpmerkingenNeergelegd [{ o with neergelegdOp := some (tot + 1) }] true twee = false ∧
    grensOpmerkingenNeergelegd [⟨.schuldeisers, tot + 1, none⟩] true twee = true ∧ grensOpmerkingenNeergelegd [⟨.werknemers, tot, none⟩] true twee = true ∧ grensOpmerkingenNeergelegd [⟨.werknemers, tot, none⟩] false twee = false := by decide +kernel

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
  /-- De dag waarop het voorstel klaar was. -/
  voorstelKlaarOp : Dag
  deriving DecidableEq, Repr

/-- Art. 2:333f lid 6: de toelichting (als die nodig is) en "indien beschikbaar" het voorstel zijn "uiterlijk zes weken voor" het besluit elektronisch toegankelijk voor de aandeelhouders en voor de ondernemingsraad of de werknemers. -/
@[artikel "2:333f" 6]
def Grenstoegang.inOrde (g : Grenstoegang) (toelichtingNodig heeftOndernemingsraad : Bool) (besluitOp : Dag) : Bool :=
  let voor (l : List (Grenskring × Dag)) := [Grenskring.aandeelhouders, grensWerknemerskant heeftOndernemingsraad].all fun k => l.any fun (wie, d) => wie == k && decide (d + 42 ≤ besluitOp)
  (!toelichtingNodig || voor g.toelichting) && (decide (besluitOp < g.voorstelKlaarOp + 42) || voor g.voorstel)

/-- **De toelichting moet er zes weken voor het besluit zijn, twee weken eerder dan het voorstel zelf.** Voor een besluit op 13 oktober 2026 is 1 september de laatste dag. Was het voorstel dan nog niet klaar, dan hoeft dat nog niet. -/
theorem art2_333f_lid6_zesWeken : let een := Datum.nr ⟨2026, 9, 1⟩; let besluit := Datum.nr ⟨2026, 10, 13⟩; let allen (d : Dag) := [(Grenskring.aandeelhouders, d), (.ondernemingsraad, d)]
    grensToegankelijkOp besluit = een ∧ (Grenstoegang.mk (allen een) (allen een) een).inOrde true true besluit = true ∧ (Grenstoegang.mk (allen (een + 1)) (allen een) een).inOrde true true besluit = false ∧
    (Grenstoegang.mk (allen (een + 1)) (allen een) een).inOrde false true besluit = true ∧ (Grenstoegang.mk (allen een) (allen (een + 1)) een).inOrde true true besluit = false ∧
    (Grenstoegang.mk (allen een) [] (een + 1)).inOrde true true besluit = true ∧ (Grenstoegang.mk (allen een) (allen een) een).inOrde true false besluit = false ∧
    (Grenstoegang.mk [(.aandeelhouders, een)] (allen een) een).inOrde true true besluit = false ∧ (Grenstoegang.mk [(.ondernemingsraad, een)] (allen een) een).inOrde true true besluit = false ∧
    titel7BesluitKan (some een) (Datum.nr ⟨2026, 10, 2⟩) = true := by decide +kernel

/-- Een advies of opmerkingen van de werknemers, en of het aan de toelichting is gehecht. -/
@[artikel "2:333f" 7]
structure Grensadvies where
  van : Titel7Adviseur
  schriftelijk : Bool
  gehecht : Bool
  deriving DecidableEq, Repr

/-- Art. 2:333f lid 7: dit advies moet aan de toelichting worden gehecht: het is schriftelijk, en van de ondernemingsraad of van een vereniging met leden bij de vennootschap of haar dochter. De medezeggenschapsraad van art. 2:314 lid 4 noemt dit
lid niet. -/
@[artikel "2:333f" 7]
def Grensadvies.moetGehecht (a : Grensadvies) (c : Concern) (partij : Nat) : Bool := a.schriftelijk && a.van.telt c partij && match a.van with
  | .medezeggenschapsraad _ => false
  | _ => true

/-- Art. 2:333f lid 7: alle adviezen die moeten, zijn gehecht. -/
@[artikel "2:333f" 7]
def grensAdviezenGehecht (as : List Grensadvies) (c : Concern) (partij : Nat) : Bool := as.all fun a => !a.moetGehecht c partij || a.gehecht

/-- **Het advies van een medezeggenschapsraad ligt wel op kantoor (art. 2:314 lid 4), maar hoeft niet aan de toelichting vast.** Dat van de ondernemingsraad en de vakbond moet allebei. -/
theorem art2_333f_lid7_medezeggenschapsraad : let c : Concern := ⟨[], []⟩; let a (v : Titel7Adviseur) : Grensadvies := ⟨v, true, false⟩
    grensAdviezenGehecht [a (.ondernemingsraad [1])] c 1 = false ∧ grensAdviezenGehecht [a (.werknemersvereniging [1])] c 1 = false ∧ grensAdviezenGehecht [a (.medezeggenschapsraad [1])] c 1 = true ∧
    (Titel7Adviseur.medezeggenschapsraad [1]).neerleggenOp c 1 .beslotenVennootschap true 5 3 = some 5 ∧ grensAdviezenGehecht [{ a (.ondernemingsraad [1]) with schriftelijk := false }] c 1 = true ∧
    grensAdviezenGehecht [{ a (.ondernemingsraad [1]) with gehecht := true }] c 1 = true ∧ grensAdviezenGehecht [a (.ondernemingsraad [2])] c 1 = true := by decide

/-! ## De accountant over de schadeloosstelling (art. 2:333g lid 2–4) -/

/-- Wat statuten of een overeenkomst met de aandeelhouders over de waarde zeggen: eigen bepalingen of "een duidelijke maatstaf". `gevolgd`: de accountant of de deskundigen hielden zich daaraan. -/
@[artikel "2:333g" 2, artikel "2:333h" 4, artikel "2:333h" 6]
inductive Grenswaarderegel where
  | geen
  | statuten (gevolgd : Bool)
  /-- `partijen`: de aandeelhouders die partij zijn bij de overeenkomst. -/
  | overeenkomst (partijen : List Nat) (gevolgd : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:333g lid 2 en 2:333h lid 4 en 6: het bericht is opgesteld "met inachtneming daarvan". -/
@[artikel "2:333g" 2, artikel "2:333h" 4, artikel "2:333h" 6]
def Grenswaarderegel.nageleefd : Grenswaarderegel → Bool
  | .geen => true
  | .statuten g | .overeenkomst _ g => g

/-- Waarmee de accountant rekening hield. -/
@[artikel "2:333g" 2]
inductive Grenswaardering where
  /-- "de eventuele marktprijs van de aandelen in de verdwijnende vennootschappen", van deze dag. -/
  | marktprijs (van : Dag)
  /-- "de waarde van de vennootschappen", en of die "exclusief de gevolgen van de voorgestelde fusie" en "volgens algemeen aanvaarde waarderingsmethoden" is bepaald. -/
  | waarde (zonderGevolgen aanvaardeMethode : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:333g lid 2: deze waardering deugt: een prijs van "vóór de aankondiging", of een waarde zonder de gevolgen van de fusie. -/
@[artikel "2:333g" 2]
def Grenswaardering.goed (aangekondigd : Dag) : Grenswaardering → Bool
  | .marktprijs d => decide (d < aangekondigd)
  | .waarde zonder aanvaard => zonder && aanvaard

/-- Wat afdeling 3A aan het werk van een accountant toevoegt (`basis`: art. 2:328). -/
@[artikel "2:333g" 2, artikel "2:333g" 3]
structure Grensaccountant where
  basis : Titel7Accountant
  /-- Zijn oordeel of de voorgestelde schadeloosstelling redelijk is; `none`: dat ontbreekt. -/
  schadeloosstellingRedelijk : Option Bool
  waarderingen : List Grenswaardering
  regel : Grenswaarderegel
  /-- Lid 3: zijn oordeel over de mededelingen van art. 2:333f lid 2 onder a–e; `none`: dat ontbreekt. -/
  oordeelSchadeloosstelling : Option Bool
  deriving DecidableEq, Repr

/-- Art. 2:333g lid 2: zijn verklaring over de schadeloosstelling is in orde. Gelden er eigen bepalingen over de waarde, dan gaan die voor. -/
@[artikel "2:333g" 2]
def Grensaccountant.schadeloosstellingsverklaring (a : Grensaccountant) (aangekondigd : Dag) : Bool :=
  a.basis.aangewezen && a.basis.voorstelOnderzocht && a.schadeloosstellingRedelijk.isSome && a.regel.nageleefd && (a.regel != .geen || a.waarderingen.any (·.goed aangekondigd))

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

/-- Art. 2:328 lid 1 en 2 met 2:333g lid 2 en 3: de accountant deed alles wat nodig is. -/
@[artikel "2:333g" 2, artikel "2:333g" 3]
def Grensaccountant.deed (a : Grensaccountant) (o : Grensonderzoek) (aangekondigd : Dag) : Bool :=
  (!o.ruil || a.basis.ruilverklaring) && (!o.ruilverslag || a.basis.verslag) && (!o.schadeloosstelling || a.schadeloosstellingsverklaring aangekondigd) && (!o.schadeloosstellingsverslag || a.schadeloosstellingsverslag)

/-- Voor voorbeelden: een accountant die alles deed, met de waarde van de vennootschap zonder de gevolgen van de fusie. -/
def grensAccountant (partij persoon : Nat) : Grensaccountant := { basis := fusieAccountant partij persoon, schadeloosstellingRedelijk := some true, waarderingen := [.waarde true true], regel := .geen, oordeelSchadeloosstelling := some true }

/-- **Een koers van na de aankondiging telt niet, want daarin zit de fusie al.** Dat geldt ook voor de koers van de dag zelf, en voor een waarde waarin de gevolgen van de fusie meetellen. Eigen regels in de statuten gaan voor. Ook "niet redelijk" is
een oordeel. -/
theorem art2_333g_lid2_waarde : let d := Datum.nr ⟨2026, 9, 1⟩; let a := grensAccountant 2 72; let met (w : Grenswaardering) := { a with waarderingen := [w] }.schadeloosstellingsverklaring d
    a.schadeloosstellingsverklaring d = true ∧ met (.marktprijs (d - 1)) = true ∧ met (.marktprijs d) = false ∧ met (.waarde false true) = false ∧ met (.waarde true false) = false ∧
    { a with waarderingen := [] }.schadeloosstellingsverklaring d = false ∧ { a with waarderingen := [], regel := .statuten true }.schadeloosstellingsverklaring d = true ∧ { a with regel := .overeenkomst [9] false }.schadeloosstellingsverklaring d = false ∧
    { a with schadeloosstellingRedelijk := some false }.schadeloosstellingsverklaring d = true ∧ { a with schadeloosstellingRedelijk := none }.schadeloosstellingsverklaring d = false ∧
    { a with basis := { a.basis with doorBestuurAangewezen := false } }.schadeloosstellingsverklaring d = false ∧ { a with basis := { a.basis with voorstelOnderzocht := false } }.schadeloosstellingsverklaring d = false := by decide +kernel

/-- **Elk deel van het onderzoek kan apart ontbreken.** Met één aandeelhouder, of als alle aandeelhouders instemmen, is er geen onderzoek nodig. -/
theorem art2_333g_lid4_vrij : let d := Datum.nr ⟨2026, 9, 1⟩; let a := grensAccountant 2 72; let alles := grensOnderzoekNodig false false true true; let niets : Grensonderzoek := ⟨false, false, false, false⟩
    alles = ⟨true, true, true, true⟩ ∧ a.deed alles d = true ∧ { a with oordeelSchadeloosstelling := none }.deed alles d = false ∧ { a with schadeloosstellingRedelijk := none }.deed alles d = false ∧
    { a with basis := { a.basis with oordeelMededelingen := none } }.deed alles d = false ∧ { a with basis := { a.basis with ruilverhoudingRedelijk := none } }.deed alles d = false ∧
    (∀ d u, grensOnderzoekNodig true false d u = niets) ∧ (∀ d u, grensOnderzoekNodig false true d u = niets) ∧ grensOnderzoekNodig false false true false = ⟨true, true, false, false⟩ ∧ grensOnderzoekNodig false false false true = ⟨true, false, true, false⟩ := by
  decide +kernel

/-! ## Het besluit van de vergadering (art. 2:333gb) -/

/-- Art. 2:333gb lid 2: meer dan "90% van de uitgebrachte stemmen" hoeft niemand te halen. Voor een icbe is dat volgens art. 2:330 lid 1, tweede zin, drie vierden; lid 1 wijkt alleen af van de eerste zin. -/
@[artikel "2:333gb" 2]
def grensPlafond (icbe : Bool) : Titel7Meerderheid := (art2_317_lid6_plafond icbe).getD ⟨9, 10, false⟩

/-- Art. 2:333gb lid 2: eisen de statuten dat er meer dan "90% van het geplaatste kapitaal is vertegenwoordigd", dan is 90% genoeg. -/
@[artikel "2:333gb" 2]
def Titel7Quorum.overDeGrens (q : Titel7Quorum) (s : Stemming) : Titel7Quorum := { q with statutair := q.statutair.map (min · ((9 * s.geplaatst + 9) / 10)) }

/-- Art. 2:333gb: de algemene vergadering besloot goed: altijd "een meerderheid van ten minste twee derden … van de uitgebrachte stemmen", en hooguit 90% als de statuten meer eisen. De rest is als bij een fusie in Nederland (`titel7VergaderingBesloot`). -/
@[artikel "2:333gb" 1, artikel "2:333gb" 2]
def grensVergaderingBesloot (b : Titel7Besluit) (w : Titel7Vergaderweg) (aangekondigd : Option Dag) (icbe zonder226 : Bool) : Bool :=
  let q := b.quorum.overDeGrens b.stemming; let eigen := { b.eigen with quorum := b.eigen.quorum.map (·.overDeGrens b.stemming) }
  { b with instemmingen := titel7Instemmingen zonder226 b.instemmingen, quorum := q, eigen }.inOrde aangekondigd (some (grensPlafond icbe)) && b.stemming.tweeDerden && w.groepen.all (·.akkoord aangekondigd b.op)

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

/-- Art. 2:333h lid 1 en 3: hij kan schadeloosstelling vragen: hij stemde tegen het voorstel, of zijn aandelen hebben geen stemrecht. Met aandeelhouders staan gelijk wie certificaten heeft "als bedoeld in artikel 118a": van een nv, met haar
medewerking uitgegeven en genoteerd. `nv`: de vennootschap is een nv. `tegenstemmen`: er zijn stemmen tegen uitgebracht; anders kan hij niet hebben tegengestemd. -/
@[artikel "2:333h" 1, artikel "2:333h" 3]
def Grensuittreder.kan (u : Grensuittreder) (nv tegenstemmen : Bool) : Bool :=
  u.certificaten.all (fun c => nv && art2_118a_volmacht c.metMedewerking true c.notering none false {}) && (u.soort == .stemrechtloos || (u.stemdeTegen && tegenstemmen))

/-- Art. 2:333h lid 1: hij vroeg het goed: aan de vennootschap waarin hij de aandelen heeft, en "binnen een maand na de datum van het besluit". -/
@[artikel "2:333h" 1]
def Grensuittreder.geldig (u : Grensuittreder) (nv tegenstemmen : Bool) (besluitOp : Dag) : Bool := u.kan nv tegenstemmen && u.aan == u.vennootschap && binnenTermijn besluitOp (.maanden 1) u.gevraagdOp

/-- Art. 2:333h lid 2: zijn aandelen "vervallen op het moment dat de fusie van kracht wordt". -/
@[artikel "2:333h" 2]
def Grensuittreder.vervalt (u : Grensuittreder) (nv tegenstemmen : Bool) (besluitOp vanKracht : Dag) : Bool := u.geldig nv tegenstemmen besluitOp && u.gevraagdOp.any (· < vanKracht)

/-- Art. 2:333h lid 1: de maand voor een verzoek is op dag `op` voorbij. -/
@[artikel "2:333h" 1]
def grensUittreedmaandVoorbij (besluitOp op : Dag) : Bool := (AlgemeneTermijnenwet.einddag besluitOp (.maanden 1)).any (· < op)

/-- Voor voorbeelden: persoon 9 stemde met 10 gewone aandelen in vennootschap 2 tegen. -/
def grensUittreder (gevraagdOp : Option Dag) : Grensuittreder := { houder := 9, vennootschap := 2, soort := .gewoon, aanduiding := "", aantal := 10, certificaten := none, stemdeTegen := true, aan := 2, gevraagdOp, betaald := 0 }

/-- **Over de grens kan elke tegenstemmer eruit, in Nederland niet.** In Nederland heeft een houder van gewone aandelen dat recht nooit, ook niet bij een nv. Wie voor stemde of wegbleef, kan het niet; wie geen stem heeft, altijd. -/
theorem art2_333h_lid1_wie : let u := grensUittreder none; let c (m : Bool) (n : Notering) : Grensuittreder := { u with certificaten := some ⟨7, m, n⟩ }
    u.kan false true = true ∧ Titel7Aandeelsoort.gewoon.kanUittreden .naamlozeVennootschap true = false ∧ { u with stemdeTegen := false }.kan false true = false ∧ { u with stemdeTegen := false, soort := .stemrechtloos }.kan false false = true ∧
    { u with soort := .winstrechtloos }.kan false true = true ∧ { u with soort := .winstrechtloos, stemdeTegen := false }.kan false true = false ∧ u.kan false false = false ∧
    (c true .gereglementeerdeMarkt).kan true true = true ∧ (c false .gereglementeerdeMarkt).kan true true = false ∧ (c true .geen).kan true true = false ∧ (c true .gereglementeerdeMarkt).kan false true = false ∧
    (c true .gereglementeerdeMarkt).opNaamVan = 7 ∧ u.opNaamVan = 9 := by decide

/-- **De maand begint met het besluit, niet met een brief van de vennootschap** zoals in art. 2:330a. Na een besluit op 2 oktober 2026 kan het tot en met maandag 2 november. Na 31 januari 2028 is 29 februari de laatste dag. Het verzoek gaat naar de
eigen vennootschap. -/
theorem art2_333h_lid1_maand : let b := Datum.nr ⟨2026, 10, 2⟩; let e := Datum.nr ⟨2026, 11, 2⟩; let j := Datum.nr ⟨2028, 1, 31⟩; let ok (b g : Dag) := (grensUittreder (some g)).geldig false true b
    ok b e = true ∧ ok b (e + 1) = false ∧ ok b b = true ∧ ok b (b - 1) = false ∧ ok j (Datum.nr ⟨2028, 2, 29⟩) = true ∧ ok j (Datum.nr ⟨2028, 3, 1⟩) = false ∧ { grensUittreder (some e) with aan := 1 }.geldig false true b = false ∧
    (grensUittreder none).geldig false true b = false ∧ grensUittreedmaandVoorbij b e = false ∧ grensUittreedmaandVoorbij b (e + 1) = true ∧
    (grensUittreder (some e)).vervalt false true b (e + 1) = true ∧ (grensUittreder (some e)).vervalt false true b e = false := by decide +kernel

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
  regel : Grenswaarderegel
  /-- `none`: nog niet beslist. -/
  uitkomst : Option α
  deriving DecidableEq, Repr

/-- Art. 2:333h lid 4 en 6: het verzoek is gedaan "binnen een maand na de datum van het besluit". -/
@[artikel "2:333h" 4, artikel "2:333h" 6]
def Grensdeskundigenbepaling.opTijd {α : Type} (x : Grensdeskundigenbepaling α) (besluitOp : Dag) : Bool := binnenTermijn besluitOp (.maanden 1) (some x.verzochtOp)

/-- Art. 2:333h lid 4 en 6: de uitkomst van de deskundigen: zij zijn onafhankelijk en benoemd door "de voorzitter van de ondernemingskamer", hielden zich aan eigen regels over de waarde, en iedereen die moest, is opgeroepen (`moet`). -/
@[artikel "2:333h" 4, artikel "2:333h" 6]
def Grensdeskundigenbepaling.bepaald {α : Type} (x : Grensdeskundigenbepaling α) (moet : List Nat) : Option α :=
  if x.doorVoorzitterVan == some .ondernemingskamer && !x.onafhankelijk.isEmpty && x.onafhankelijk.all id && x.regel.nageleefd && moet.all x.opgeroepen.contains then x.uitkomst else none

/-- Art. 2:333h lid 5 en 7: de bepaling bindt deze houder: hij heeft aandelen "van dezelfde soort of aanduiding", en als het bericht op een overeenkomst berust, is hij daar partij bij. -/
@[artikel "2:333h" 5, artikel "2:333h" 7]
def Grensdeskundigenbepaling.bindt {α : Type} (x : Grensdeskundigenbepaling α) (houder vennootschap : Nat) (soort : Titel7Aandeelsoort) (aanduiding : String) : Bool :=
  x.vennootschap == vennootschap && x.soort == soort && x.aanduiding == aanduiding && match x.regel with
    | .overeenkomst partijen _ => partijen.contains houder
    | .geen | .statuten _ => true

/-- Art. 2:333h lid 4 en 5: de schadeloosstelling per aandeel voor wie eruit stapt: het voorgestelde bedrag, of wat de deskundigen daarboven bepaalden, ook op verzoek van een ander. `verzoekers`: wie een geldig verzoek van lid 1 deed; alleen zij
kunnen deskundigen vragen. `none`: er is geen voorstel, of de deskundigen beslisten nog niet. -/
@[artikel "2:333h" 4, artikel "2:333h" 5]
def Grensuittreder.perAandeel (u : Grensuittreder) (voorgesteld : Option Nat) (xs : List (Grensdeskundigenbepaling Nat)) (verzoekers : List Nat) (besluitOp : Dag) (moet : List Nat) : Option Nat :=
  (xs.filter fun x => verzoekers.contains x.verzoeker && x.opTijd besluitOp && x.bindt u.houder u.vennootschap u.soort u.aanduiding).foldr (fun x m => m.bind fun m => (x.bepaald moet).map (max m)) voorgesteld

/-- Art. 2:333h lid 6: wie om een nieuwe ruilverhouding kan vragen: een aandeelhouder die geen verzoek van lid 1 kon doen, of het niet deed. -/
@[artikel "2:333h" 6]
def grensRuilverzoekKan (houders verzoekers : List Nat) (wie : Nat) : Bool := houders.contains wie && !verzoekers.contains wie

/-- Art. 2:333h lid 6, tweede zin: verhouding `n` is ten minste zo goed als `v`. Een verhouding is zoveel nieuwe aandelen voor zoveel oude. -/
@[artikel "2:333h" 6]
def grensNietNadelig (v n : Nat × Nat) : Bool := decide (0 < n.2 ∧ v.1 * n.2 ≤ n.1 * v.2)

/-- Art. 2:333h lid 6 en 7: de ruilverhouding waar een houder recht op heeft: die van het voorstel, of de betere die de deskundigen bepaalden. Zolang zij niet beslisten, blijft die van het voorstel staan. -/
@[artikel "2:333h" 6, artikel "2:333h" 7]
def grensRuilverhouding (voorstel : Nat × Nat) (xs : List (Grensdeskundigenbepaling (Nat × Nat))) (houders verzoekers : List Nat) (besluitOp : Dag) (moet : List Nat) (houder vennootschap : Nat) (soort : Titel7Aandeelsoort) (aanduiding : String) : Nat × Nat :=
  if verzoekers.contains houder then voorstel
  else (xs.filter fun x => grensRuilverzoekKan houders verzoekers x.verzoeker && x.opTijd besluitOp && x.bindt houder vennootschap soort aanduiding).foldr (fun x v => (x.bepaald moet).elim v fun n => if grensNietNadelig v n then n else v) voorstel

/-- Art. 2:333h lid 7, laatste zin: de aandeelhouder "wordt … gecompenseerd door bijbetaling van een bedrag in geld": het verschil tussen de twee verhoudingen, maal de waarde van een nieuw aandeel. Hoe het verschil in geld wordt omgerekend, zegt het lid
niet. -/
@[artikel "2:333h" 7]
def grensBijbetaling (aantal waardeNieuwAandeel : Nat) (voorstel bepaald : Nat × Nat) : Nat := (aantal * bepaald.1 * voorstel.2 - aantal * voorstel.1 * bepaald.2) * waardeNieuwAandeel / (voorstel.2 * bepaald.2)

-- Art. 2:333h lid 4 en 6: "De artikelen 351 en 352 zijn van toepassing": de deskundigen hebben dezelfde bevoegdheden als onderzoekers bij een enquête.
attribute [artikel "2:333h" 4, artikel "2:333h" 6]
  art2_351_lid1_inzage art2_351_lid1_inlichtingsplicht art2_351_lid2_machtiging art2_351_lid2_inlichtingen art2_351_lid3_toegestaan
  art2_351_lid4_hoor art2_351_lid4_geheim art2_351_lid5_uitsluitingVervalt art2_352_lid1_bevelen art2_352_lid2_last art2_352_lid2_binnentreden

/-- Voor voorbeelden: persoon 9 vroeg op 2 november 2026 om deskundigen, en die bepaalden dit. -/
def grensBepaling {α : Type} (uitkomst : Option α) : Grensdeskundigenbepaling α :=
  { vennootschap := 2, soort := .gewoon, aanduiding := "", verzoeker := 9, verzochtOp := Datum.nr ⟨2026, 11, 2⟩, doorVoorzitterVan := some .ondernemingskamer, onafhankelijk := [true], opgeroepen := [1, 2], regel := .geen, uitkomst }

/-- **Vraagt één uittreder om deskundigen, dan krijgen alle uittreders met zulke aandelen het hogere bedrag**, behalve als het op een overeenkomst berust waar zij geen partij bij zijn. Zolang de deskundigen niet beslisten, staat het bedrag voor
niemand vast. Lager kan het niet worden. Wie geen schadeloosstelling vroeg, kan hier ook geen deskundigen vragen. -/
theorem art2_333h_lid4_5_deskundigen : let b := Datum.nr ⟨2026, 10, 2⟩; let u := grensUittreder (some b); let ander := { u with houder := 10 }; let x := grensBepaling (some 120)
    let krijgt (u : Grensuittreder) (x : Grensdeskundigenbepaling Nat) := u.perAandeel (some 100) [x] [9, 10] b [1, 2]
    krijgt u x = some 120 ∧ krijgt ander x = some 120 ∧ u.perAandeel (some 100) [] [9, 10] b [1, 2] = some 100 ∧ krijgt ander { x with regel := .overeenkomst [9] true } = some 100 ∧ krijgt u { x with regel := .overeenkomst [9] true } = some 120 ∧
    krijgt ander { x with regel := .statuten true } = some 120 ∧ krijgt ander { x with uitkomst := none } = none ∧ krijgt u (grensBepaling (some 80)) = some 100 ∧ krijgt { ander with aanduiding := "B" } x = some 100 ∧
    krijgt { ander with soort := .stemrechtloos } x = some 100 ∧ u.perAandeel (some 100) [x] [10] b [1, 2] = some 100 ∧ krijgt u { x with verzochtOp := x.verzochtOp + 1 } = some 100 ∧ u.perAandeel none [x] [9] b [1, 2] = none := by decide +kernel

/-- **De deskundigen komen van de voorzitter van de ondernemingskamer, en beide vennootschappen worden gehoord.** Ook moeten zij onafhankelijk zijn en zich aan de regels van de statuten of de overeenkomst houden. -/
theorem art2_333h_lid4_eisen : let x := grensBepaling (some 120)
    x.bepaald [1, 2] = some 120 ∧ { x with doorVoorzitterVan := none }.bepaald [1, 2] = none ∧ { x with onafhankelijk := [] }.bepaald [1, 2] = none ∧ { x with onafhankelijk := [true, false] }.bepaald [1, 2] = none ∧
    { x with opgeroepen := [1] }.bepaald [1, 2] = none ∧ { x with opgeroepen := [2] }.bepaald [1, 2] = none ∧ { x with regel := .statuten false }.bepaald [1, 2] = none ∧ { x with regel := .overeenkomst [9] false }.bepaald [1, 2] = none := by decide

/-- **Wie blijft, kan een betere ruilverhouding vragen, en alle blijvers met zulke aandelen profiteren mee. Wie geld vroeg, niet.** Zes nieuwe voor vijf oude in plaats van één voor één levert bij 10 aandelen van 100 euro 200 euro op. Een slechtere uitkomst telt niet. -/
theorem art2_333h_lid6_7_ruil : let b := Datum.nr ⟨2026, 10, 2⟩; let x := grensBepaling (some (6, 5))
    let krijgt (x : Grensdeskundigenbepaling (Nat × Nat)) (verzoekers : List Nat) (wie : Nat) := grensRuilverhouding (1, 1) [x] [9, 10, 11] verzoekers b [1, 2] wie 2 .gewoon ""
    krijgt x [11] 9 = (6, 5) ∧ krijgt x [11] 10 = (6, 5) ∧ krijgt x [11] 11 = (1, 1) ∧ krijgt x [9] 10 = (1, 1) ∧ krijgt { x with verzoeker := 99 } [] 9 = (1, 1) ∧ krijgt { x with uitkomst := some (4, 5) } [] 9 = (1, 1) ∧
    krijgt { x with uitkomst := none } [] 9 = (1, 1) ∧ krijgt { x with regel := .overeenkomst [9] true } [] 10 = (1, 1) ∧ krijgt { x with regel := .overeenkomst [9] true } [] 9 = (6, 5) ∧ krijgt { x with verzochtOp := x.verzochtOp + 1 } [] 9 = (1, 1) ∧
    krijgt { x with opgeroepen := [2] } [] 9 = (1, 1) ∧ grensRuilverhouding (1, 1) [x] [9, 10] [] b [1, 2] 10 2 .stemrechtloos "" = (1, 1) ∧
    grensBijbetaling 10 100 (1, 1) (6, 5) = 200 ∧ grensBijbetaling 10 100 (1, 1) (1, 1) = 0 := by decide +kernel

/-- **Het verzoek maakt het nooit slechter.** Wat de deskundigen ook bepalen, de verhouding is ten minste zo goed als die van het voorstel. -/
theorem art2_333h_lid6_nooitNadelig (v : Nat × Nat) (hv : 0 < v.2) (x : Grensdeskundigenbepaling (Nat × Nat)) (hs ws : List Nat) (b : Dag) (moet : List Nat) (h n : Nat) (s : Titel7Aandeelsoort) (a : String) :
    grensNietNadelig v (grensRuilverhouding v [x] hs ws b moet h n s a) = true := by
  have hzelf : grensNietNadelig v v = true := by simp [grensNietNadelig, hv]
  unfold grensRuilverhouding
  split
  · exact hzelf
  · simp only [List.filter_cons, List.filter_nil]
    split
    · simp only [List.foldr_cons, List.foldr_nil]
      cases x.bepaald moet with
      | none => exact hzelf
      | some n =>
        show grensNietNadelig v (if grensNietNadelig v n then n else v) = true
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
