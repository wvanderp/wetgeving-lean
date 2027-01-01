import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Grensoverschrijdend

/-!
# Burgerlijk Wetboek Boek 2, titel 7: wat fusie, splitsing en omzetting over de grens delen (2): de notaris en de registers

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Vervolg op `Grensoverschrijdend.lean`. Gaat er een vennootschap Nederland uit, dan geeft de notaris een verklaring af (art. 2:333i lid 3–10; bij splitsing art. 2:334uu, bij omzetting art. 2:335l). Komt er een binnen, dan vertrouwt hij op het
attest uit de andere lidstaat (art. 2:333ia; art. 2:334vv en 2:335m). Of een vennootschap alle voorschriften heeft gevolgd, rekent het traject uit (bij fusie: `Grensfusietraject.verklaringMag`).

**Wat zonder regel blijft.** Art. 2:333i lid 4, slotzin, en 2:333ia lid 2, tweede zin: aanvragen en stukken indienen "kan langs elektronische weg". Het mag dus ook op papier, en daarom vraagt geen regel hoe het ging. Art. 2:333i lid 8, eerste zin: bij ernstige twijfel "neemt" de notaris wat hij
weet "in aanmerking". Dat is hoe hij tot zijn oordeel komt; het oordeel zelf is invoer (`Grenstwijfel`).

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:333i lid 4 onder d: besloot het bestuur (art. 2:331 of 2:333ga), dan is er geen "besluit … genomen door de algemene vergadering" om informatie over te geven. Andere lezing: dan gaat het om het bestuursbesluit.
- Art. 2:333i lid 5: zolang iemand nog een verzoek van art. 2:333h lid 1 kan doen, staat niet vast dat er "geen verzoek … is ingediend", en wacht de notaris. Zo is ook art. 2:330a lid 3 gelezen. Besloten de andere vennootschappen dat de verkrijger betaalt, dan hoeft hij niet te wachten: "tenzij" slaat op
  alle gevallen ervoor. Andere lezing: hij kijkt alleen naar wat er al is.
- Art. 2:333i lid 5: "de andere fuserende vennootschappen" zijn alle andere, niet de vennootschap die de verklaring vraagt. Andere lezing: één andere is genoeg.
- Art. 2:333i lid 5, laatste zin: "tevens": de notaris vermeldt de verzettermijn altijd, niet alleen als de verkrijger later betaalt. Andere lezing: de zin hoort bij "In dat geval".
- Art. 2:333i lid 6: de drie maanden binden de notaris, maar een late verklaring blijft een verklaring: de wet noemt geen gevolg. De acht en negen maanden zijn wel harde grenzen, want daarna "geeft" hij haar "niet af". Andere lezing: na
  elke termijn is zijn bevoegdheid voorbij.
- Art. 2:333i lid 6: wat pas na de passende termijn of na acht maanden is hersteld, telt niet; dan is een nieuwe aanvraag nodig. Zonder termijn van de notaris is er geen herstel bij deze aanvraag: wat op de dag van de ontvangst
  nog niet in orde was, blijft een gebrek (`Grensaanvraag.toetsdag`). Andere lezing: herstel mag altijd.
- Art. 2:333i lid 6: geeft de notaris tijd voor herstel, dan hoeft hij pas aan het eind daarvan te beslissen, ook als de drie maanden dan voorbij zijn: anders was een termijn tot acht maanden zinloos. Andere lezing: de drie maanden blijven gelden, en langer herstel kan alleen samen met een verlenging.
- Art. 2:333i lid 9, tweede zin: meldt de notaris de vertraging niet voor het einde van de zes maanden, dan blijft zijn beslistermijn zes maanden. Andere lezing: de negen maanden gelden ook dan, en de melding is alleen een plicht.
- Art. 2:333i lid 9: de verlenging en de negen maanden zijn er alleen voor de beoordeling van ernstige twijfel (lid 8). Andere lezing: ook voor een gewoon ingewikkeld dossier.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De aanvraag (art. 2:333i lid 4) -/

/-- Wat de vennootschap bij de aanvraag overlegt. -/
@[artikel "2:333i" 4]
inductive Grensaanvraagstuk where
  /-- a. -/
  | voorstel
  /-- b: "indien zij beschikbaar zijn". -/
  | toelichting | accountantsverklaring | accountantsverslag
  /-- b: "het advies of opmerkingen, genoemd in artikel 314 lid 4": het hoeveelste van de ontvangen adviezen. -/
  | advies (nummer : Nat)
  /-- c: "alle … ingediende opmerkingen": de hoeveelste van de opmerkingen. -/
  | opmerking (nummer : Nat)
  /-- d: "informatie over het besluit … genomen door de algemene vergadering". -/
  | besluit
  /-- e: "informatie over het aantal werknemers ten tijde van het opstellen van het fusievoorstel". -/
  | aantalWerknemers
  /-- f: "informatie over het bestaan van dochtermaatschappijen en hun respectieve woonplaats". -/
  | dochters
  /-- g: "informatie over de nakoming van verbintenissen … ten aanzien van overheidsinstanties". -/
  | overheidsinstanties
  deriving DecidableEq, Repr

/-- Welke stukken er zijn. Ook een stuk dat niet hoefde, maar er wel is, telt: "indien zij beschikbaar zijn". -/
@[artikel "2:333i" 4]
structure Grensbeschikbaar where
  toelichting : Bool
  /-- De nummers van de adviezen en van de opmerkingen. -/
  adviezen : List Nat
  accountantsverklaring : Bool
  accountantsverslag : Bool
  opmerkingen : List Nat
  /-- De algemene vergadering besloot, en niet het bestuur. -/
  vergaderingBesloot : Bool
  deriving DecidableEq, Repr

/-- Art. 2:333i lid 4 onder a–g: wat er bij deze aanvraag hoort. Informatie over werknemers, dochters en overheden hoort er altijd bij, ook als het antwoord "geen" is. -/
@[artikel "2:333i" 4]
def grensAanvraagstukken (b : Grensbeschikbaar) : List Grensaanvraagstuk :=
  let als (x : Bool) (s : Grensaanvraagstuk) := if x then [s] else []
  .voorstel :: als b.toelichting .toelichting ++ b.adviezen.map .advies ++ als b.accountantsverklaring .accountantsverklaring ++ als b.accountantsverslag .accountantsverslag ++ b.opmerkingen.map .opmerking ++
    als b.vergaderingBesloot .besluit ++ [.aantalWerknemers, .dochters, .overheidsinstanties]

/-- Ernstige twijfels van de notaris over het doel (art. 2:333i lid 8 en 9). -/
@[artikel "2:333i" 8, artikel "2:333i" 9]
structure Grenstwijfel where
  /-- De dag waarop zijn twijfels waren weggenomen. `none`: niet. -/
  weggenomenOp : Option Dag
  /-- Er is "aanvullende informatie" of zijn "aanvullende onderzoeksactiviteiten" nodig, en de notaris verlengde de termijn. -/
  verlengd : Bool
  /-- Het lukt "vanwege de complexiteit" niet binnen zes maanden (oordeel), en wanneer de notaris de redenen meedeelde. -/
  complex : Bool
  vertragingGemeldOp : Option Dag
  deriving DecidableEq, Repr

/-- De aanvraag van één vennootschap, en wat de notaris bij zijn onderzoek vond. -/
@[artikel "2:333i" 3, artikel "2:333i" 4, artikel "2:333i" 6, artikel "2:333i" 7]
structure Grensaanvraag where
  /-- De dag waarop de notaris "de documenten en de informatie" heeft ontvangen. -/
  ontvangenOp : Dag
  stukken : List Grensaanvraagstuk
  /-- Elk ander voorschrift dat niet was nageleefd dan wat uit het traject zelf blijkt, zoals een eis van de statuten, met de dag waarop dat is hersteld. `none`: niet hersteld. -/
  gebreken : List (Option Dag)
  /-- De laatste dag van de "passende termijn" die de notaris voor herstel gaf. `none`: die gaf hij niet; hij "kan" dat doen. -/
  hersteltermijnTot : Option Dag
  /-- Lid 7: hij stelt vast dat het "is opgezet voor onrechtmatige of frauduleuze doeleinden … of voor criminele doeleinden" (oordeel). -/
  onrechtmatigDoel : Bool
  /-- Lid 8: `none`: hij heeft geen ernstige twijfels. -/
  twijfel : Option Grenstwijfel
  deriving DecidableEq, Repr

vereist WetOpHetNotarisambt art "21" lid 2 voor Grensaanvraag omdat "art. 2:333i lid 7: de notaris moet zijn dienst ook weigeren volgens art. 21 lid 2"

/-! ## Termijnen en weigering (art. 2:333i lid 6–9) -/

/-- De dag waarop zoveel maanden na de ontvangst voorbij zijn: de laatste dag van die termijn. -/
@[artikel "2:333i" 6, artikel "2:333i" 9]
def Grensaanvraag.na (a : Grensaanvraag) (maanden : Nat) : Option Dag := AlgemeneTermijnenwet.einddag a.ontvangenOp (.maanden maanden)

/-- Art. 2:333i lid 6, vierde en vijfde zin: de laatste dag voor herstel: die van de notaris, maar "in ieder geval maximaal acht maanden" na de ontvangst. -/
@[artikel "2:333i" 6]
def Grensaanvraag.herstelUiterlijk (a : Grensaanvraag) : Option Dag := a.hersteltermijnTot.bind fun tot => (a.na 8).map (min tot)

/-- Art. 2:333i lid 6, vierde zin: tot en met welke dag een verzuim bij deze aanvraag is hersteld, gezien op dag `op`. `none`: de notaris gaf geen tijd voor herstel. -/
@[artikel "2:333i" 6]
def Grensaanvraag.hersteldTot (a : Grensaanvraag) (op : Dag) : Option Dag := a.herstelUiterlijk.map (min op)

/-- Art. 2:333i lid 6: de dag waarop alles in orde moet zijn, gezien op dag `op`: de dag van de ontvangst, of wat binnen de termijn voor herstel is goedgemaakt. -/
@[artikel "2:333i" 6]
def Grensaanvraag.toetsdag (a : Grensaanvraag) (op : Dag) : Dag := max a.ontvangenOp ((a.hersteldTot op).getD a.ontvangenOp)

/-- Art. 2:333i lid 6: op dag `op` is elk gebrek op tijd hersteld. Anders "geeft de verklaring niet af". -/
@[artikel "2:333i" 6]
def Grensaanvraag.hersteld (a : Grensaanvraag) (op : Dag) : Bool := a.gebreken.all fun h => h.any fun d => decide (d ≤ op) && a.herstelUiterlijk.any (d ≤ ·)

/-- Art. 2:333i lid 9, derde zin: ernstige twijfels zijn op dag `op` weggenomen, "binnen een termijn van maximaal negen maanden" na de ontvangst. -/
@[artikel "2:333i" 8, artikel "2:333i" 9]
def Grensaanvraag.zonderTwijfel (a : Grensaanvraag) (op : Dag) : Bool := a.twijfel.all fun t => t.weggenomenOp.any fun d => decide (d ≤ op) && (a.na 9).any (d ≤ ·)

/-- Art. 2:333i lid 6, 7 en 9: de notaris mag de verklaring op dag `op` afgeven, voor zover het van zijn eigen onderzoek afhangt. `nodig`: de stukken die bij de aanvraag horen (`grensAanvraagstukken`). -/
@[artikel "2:333i" 3, artikel "2:333i" 4, artikel "2:333i" 6, artikel "2:333i" 7, artikel "2:333i" 9]
def Grensaanvraag.mag (a : Grensaanvraag) (nodig : List Grensaanvraagstuk) (op : Dag) : Bool :=
  decide (a.ontvangenOp ≤ op) && nodig.all a.stukken.contains && a.hersteld op && !a.onrechtmatigDoel && a.zonderTwijfel op

/-- Art. 2:333i lid 6 en 9: de laatste dag waarop de notaris moet hebben beslist: "binnen drie maanden", zes na een verlenging wegens twijfel, en hooguit negen als het te complex is en hij dat voor het einde van de zes maanden meldde. Gaf hij een
termijn voor herstel, dan loopt het ten minste tot het einde daarvan. -/
@[artikel "2:333i" 6, artikel "2:333i" 9]
def Grensaanvraag.beslissenUiterlijk (a : Grensaanvraag) : Option Dag :=
  let maanden := match a.twijfel with
    | none => 3
    | some t => if !t.verlengd then 3 else if t.complex && t.vertragingGemeldOp.any (fun d => (a.na 6).any (d ≤ ·)) then 9 else 6
  (a.na maanden).map fun d => a.herstelUiterlijk.elim d (max d)

/-- Art. 2:333i lid 6, derde zin: geeft de notaris de verklaring niet af, dan "stelt" hij de vennootschap "in kennis van de redenen voor zijn besluit". -/
@[artikel "2:333i" 6]
def grensBeslissingInOrde (afgegeven redenenMeegedeeld : Bool) : Bool := afgegeven || redenenMeegedeeld

/-- Waar de notaris bij ernstige twijfel informatie kan halen. -/
@[artikel "2:333i" 8]
inductive Grensbron where
  /-- a. -/
  | vennootschap
  /-- a: een instantie "van een lidstaat of lidstaten"; `euOfEer`: van de Europese Unie of de Europese Economische Ruimte. -/
  | instantie (euOfEer : Bool)
  /-- b. -/
  | deskundige (onafhankelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:333i lid 8: de notaris kan deze bron raadplegen, als hij ernstige twijfels heeft. -/
@[artikel "2:333i" 8]
def Grensaanvraag.raadpleegt (a : Grensaanvraag) (b : Grensbron) : Bool := a.twijfel.isSome && match b with
  | .vennootschap => true
  | .instantie euOfEer => euOfEer
  | .deskundige onafhankelijk => onafhankelijk

/-- Art. 2:333i lid 8, laatste zin: wat iemand van de kosten van die beoordeling draagt: alles als hij de aanvrager is, en anders niets. -/
@[artikel "2:333i" 8]
def grensOnderzoekskosten (kosten aanvrager wie : Nat) : Nat := if wie == aanvrager then kosten else 0

/-- Voor voorbeelden: alles is er, de algemene vergadering besloot, en er zijn een toelichting en accountantsstukken. -/
def grensBeschikbaar : Grensbeschikbaar := { toelichting := true, adviezen := [], accountantsverklaring := true, accountantsverslag := true, opmerkingen := [], vergaderingBesloot := true }

/-- Voor voorbeelden: op deze dag ontving de notaris alles, en hij vond niets verkeerd. -/
def grensAanvraag (ontvangenOp : Dag) : Grensaanvraag := { ontvangenOp, stukken := grensAanvraagstukken grensBeschikbaar, gebreken := [], hersteltermijnTot := none, onrechtmatigDoel := false, twijfel := none }

/-- **Zonder opgave van werknemers, dochters en schulden aan de overheid komt er geen verklaring.** Een advies of opmerking hoort er alleen bij als die er is. -/
theorem art2_333i_lid4_stukken : let d := Datum.nr ⟨2026, 12, 1⟩; let a := grensAanvraag d; let nodig := grensAanvraagstukken grensBeschikbaar; let zonder (s : Grensaanvraagstuk) := { a with stukken := a.stukken.filter (· != s) }
    a.mag nodig d = true ∧ a.mag nodig (d - 1) = false ∧ [Grensaanvraagstuk.voorstel, .toelichting, .accountantsverklaring, .accountantsverslag, .besluit, .aantalWerknemers, .dochters, .overheidsinstanties].all (fun s => (zonder s).mag nodig d == false) = true ∧
    a.mag (grensAanvraagstukken { grensBeschikbaar with adviezen := [0] }) d = false ∧ a.mag (grensAanvraagstukken { grensBeschikbaar with opmerkingen := [0] }) d = false ∧
    { a with stukken := .opmerking 0 :: a.stukken }.mag (grensAanvraagstukken { grensBeschikbaar with opmerkingen := [0, 1] }) d = false ∧ { a with stukken := .opmerking 1 :: .opmerking 0 :: a.stukken }.mag (grensAanvraagstukken { grensBeschikbaar with opmerkingen := [0, 1] }) d = true ∧
    (zonder .besluit).mag (grensAanvraagstukken { grensBeschikbaar with vergaderingBesloot := false }) d = true ∧ (zonder .toelichting).mag (grensAanvraagstukken { grensBeschikbaar with toelichting := false }) d = true ∧
    (zonder .accountantsverklaring).mag (grensAanvraagstukken { grensBeschikbaar with accountantsverklaring := false }) d = true ∧ (zonder .accountantsverslag).mag (grensAanvraagstukken { grensBeschikbaar with accountantsverslag := false }) d = true := by decide +kernel

/-- **Een fout is te herstellen, maar nooit langer dan acht maanden.** De notaris ontving alles op 30 juni 2027. Ook als hij tot eind maart tijd geeft, is 29 februari 2028 de laatste dag. Geeft hij zelf een kortere termijn, dan telt die; geeft
hij er geen, dan komt er geen verklaring. -/
theorem art2_333i_lid6_herstel : let d := Datum.nr ⟨2027, 6, 30⟩; let feb := Datum.nr ⟨2028, 2, 29⟩; let laat := Datum.nr ⟨2028, 6, 1⟩; let a (tot hersteld : Option Dag) := { grensAanvraag d with gebreken := [hersteld], hersteltermijnTot := tot }
    (a (some (feb + 31)) (some feb)).herstelUiterlijk = some feb ∧ (a (some (feb + 31)) (some feb)).hersteld laat = true ∧ (a (some (feb + 31)) (some (feb + 1))).hersteld laat = false ∧ (a (some (feb - 9)) (some (feb - 9))).hersteld laat = true ∧
    (a (some (feb - 9)) (some (feb - 8))).hersteld laat = false ∧ (a none (some d)).hersteld laat = false ∧ (a (some feb) none).hersteld laat = false ∧ (a (some feb) (some feb)).hersteld (feb - 1) = false ∧
    (a (some feb) none).mag [] laat = false ∧ (a (some feb) (some feb)).mag [] laat = true ∧
    (a none none).toetsdag laat = d ∧ (a none none).hersteldTot laat = none ∧ (a (some feb) none).toetsdag laat = feb ∧ (a (some feb) none).toetsdag (feb - 9) = feb - 9 ∧ (a (some (feb + 31)) none).toetsdag laat = feb := by decide +kernel

/-- **Drie maanden om te beslissen, zes bij twijfel, negen als het ingewikkeld is.** De notaris ontving alles op 1 december 2026: 1 maart, 1 juni en 1 september 2027. De negen maanden krijgt hij alleen als hij de vertraging uiterlijk op 1 juni uitlegt.
Zonder verlenging blijft het bij drie. -/
theorem art2_333i_lid6_9_termijnen : let d := Datum.nr ⟨2026, 12, 1⟩; let jun := Datum.nr ⟨2027, 6, 1⟩; let met (verlengd complex : Bool) (gemeld : Option Dag) := { grensAanvraag d with twijfel := some ⟨none, verlengd, complex, gemeld⟩ }.beslissenUiterlijk
    (grensAanvraag d).beslissenUiterlijk = some (Datum.nr ⟨2027, 3, 1⟩) ∧ met true false none = some jun ∧ met false false none = some (Datum.nr ⟨2027, 3, 1⟩) ∧ met true true (some jun) = some (Datum.nr ⟨2027, 9, 1⟩) ∧
    met true true (some (jun + 1)) = some jun ∧ met true true none = some jun ∧ met true false (some jun) = some jun ∧ { grensAanvraag d with hersteltermijnTot := some (jun + 5) }.beslissenUiterlijk = some (jun + 5) ∧
    { grensAanvraag d with hersteltermijnTot := some (d + 9) }.beslissenUiterlijk = some (Datum.nr ⟨2027, 3, 1⟩) := by decide +kernel

/-- **Blijft de notaris twijfelen, dan komt er geen verklaring**, en na negen maanden is het te laat om zijn twijfel nog weg te nemen. Is het doel crimineel, dan helpt niets meer. Hij vertelt waarom. -/
theorem art2_333i_lid7_9_twijfel : let d := Datum.nr ⟨2026, 12, 1⟩; let sep := Datum.nr ⟨2027, 9, 1⟩; let met (weg : Option Dag) := { grensAanvraag d with twijfel := some ⟨weg, true, true, some d⟩ }
    (met none).mag [] (sep + 9) = false ∧ (met (some sep)).mag [] sep = true ∧ (met (some sep)).mag [] (sep - 1) = false ∧ (met (some (sep + 1))).mag [] (sep + 9) = false ∧ { grensAanvraag d with onrechtmatigDoel := true }.mag [] sep = false ∧
    grensBeslissingInOrde false false = false ∧ grensBeslissingInOrde false true = true ∧ grensBeslissingInOrde true false = true := by decide +kernel

/-- **Alleen bij ernstige twijfel mag de notaris op kosten van de aanvrager verder zoeken**, bij de vennootschap, bij instanties in de Europese Unie of Europese Economische Ruimte, en bij onafhankelijke deskundigen. -/
theorem art2_333i_lid8_bronnen : let a := grensAanvraag 0; let t := { a with twijfel := some ⟨none, false, false, none⟩ }
    [Grensbron.vennootschap, .instantie true, .deskundige true].all t.raadpleegt = true ∧ t.raadpleegt (.instantie false) = false ∧ t.raadpleegt (.deskundige false) = false ∧ (∀ b, a.raadpleegt b = false) ∧
    grensOnderzoekskosten 5000 2 2 = 5000 ∧ grensOnderzoekskosten 5000 2 1 = 0 := by
  refine ⟨by decide, by decide, by decide, fun _ => rfl, by decide, by decide⟩

/-! ## De schadeloosstelling en de verklaring (art. 2:333i lid 3 en 5) -/

/-- Art. 2:333i lid 5: niemand kan nog een verzoek doen (`maandVoorbij`) en elke schadeloosstelling is betaald, "tenzij de andere fuserende vennootschappen hebben besloten dat de verkrijgende vennootschap de schadeloosstelling moet voldoen": dan hoeft hij op geen van beide te wachten.
Per vordering: het bedrag (`none`: de deskundigen beslisten nog niet) en wat is betaald. Anders dan in art. 2:330a lid 3 hoeft de vennootschap zelf niet mee te besluiten. -/
@[artikel "2:333i" 5]
def grensSchadeloosgesteld (maandVoorbij : Bool) (vorderingen : List (Option Nat × Nat)) (andere besloten : List Nat) : Bool :=
  titel7NotarisMagPasseren vorderingen andere besloten && (maandVoorbij || titel7VerkrijgerVoldoet andere besloten)

/-- Art. 2:333i lid 5: moet de verkrijger betalen, dan doet zij dat uiterlijk "binnen twee maanden na het van kracht worden". Eerder mag ook. -/
@[artikel "2:333i" 5]
def grensOpTijdNabetaald (vanKracht : Dag) (betaaldOp : Option Dag) : Bool := betaaldOp.any fun d => (AlgemeneTermijnenwet.einddag vanKracht (.maanden 2)).any (d ≤ ·)

/-- **Zolang de deskundigen rekenen, wacht de notaris, tenzij de verkrijger later betaalt.** Dan hoeft hij ook de maand voor verzoeken niet af te wachten. Daarover besluiten de andere vennootschappen; in Nederland moeten zij allemaal. De verkrijger heeft dan twee maanden: na 31 december 2027 tot en met 29 februari 2028;
betalen voor de fusie werkt, is ook goed. -/
theorem art2_333i_lid5_betalen : let d := Datum.nr ⟨2027, 12, 31⟩; let f := Datum.nr ⟨2028, 2, 29⟩; let g := grensSchadeloosgesteld true
    g [] [1] [] = true ∧ g [(some 100, 100)] [1] [] = true ∧ g [(some 100, 99)] [1] [] = false ∧ g [(none, 500)] [1] [] = false ∧ grensSchadeloosgesteld false [] [1] [] = false ∧ grensSchadeloosgesteld false [(some 100, 100)] [1] [] = false ∧ grensSchadeloosgesteld false [] [1] [1] = true ∧
    g [(none, 0)] [1] [1] = true ∧ g [(none, 0)] [1, 3] [1] = false ∧ titel7NotarisMagPasseren [(none, 0)] [1, 2] [1] = false ∧ titel7NotarisMagPasseren [(none, 0)] [1, 2] [1, 2] = true ∧
    grensOpTijdNabetaald d (some f) = true ∧ grensOpTijdNabetaald d (some (f + 1)) = false ∧ grensOpTijdNabetaald d (some (d - 1)) = true ∧ grensOpTijdNabetaald d none = false := by decide +kernel

/-- Wat in de verklaring van de notaris staat. -/
@[artikel "2:333i" 3, artikel "2:333i" 5]
structure Grensverklaring where
  /-- Lid 3: "dat de vormvoorschriften in acht zijn genomen voor alle besluiten", "en dat voor het overige de … voorschriften zijn nageleefd". -/
  vormvoorschriftenBesluiten : Bool
  overigeVoorschriften : Bool
  /-- Lid 5: dat er een verzoek om schadeloosstelling is, en een verzoek om deskundigen daarover. -/
  uittreedverzoek : Bool
  deskundigenverzoek : Bool
  /-- Lid 5: "wanneer de termijn van drie maanden … is verstreken of zal verstrijken". -/
  verzetTotEnMet : Option Dag
  /-- Lid 5: dat er een verzoek over de ruilverhouding is (art. 2:333h lid 6). -/
  ruilverzoek : Bool
  deriving DecidableEq, Repr

/-- Wat er op de dag van de verklaring aan verzoeken is, voor de vermeldingen van lid 5. -/
@[artikel "2:333i" 5]
structure Grensverzoekenstand where
  /-- De verkrijger moet de schadeloosstelling voldoen. -/
  verkrijgerVoldoet : Bool
  uittreedverzoek : Bool
  deskundigenverzoek : Bool
  ruilverzoek : Bool
  deriving DecidableEq, Repr

/-- Art. 2:333i lid 3 en 5: de verklaring is volledig. Een verzoek om schadeloosstelling staat erin als de verkrijger nog moet betalen. De laatste dag van het verzet klopt (`grensVerzetmaanden`). -/
@[artikel "2:333i" 3, artikel "2:333i" 5]
def Grensverklaring.volledig (v : Grensverklaring) (s : Grensverzoekenstand) (aangekondigd : Option Dag) : Bool :=
  v.vormvoorschriftenBesluiten && v.overigeVoorschriften && (!(s.verkrijgerVoldoet && s.uittreedverzoek) || v.uittreedverzoek) && (!(s.verkrijgerVoldoet && s.deskundigenverzoek) || v.deskundigenverzoek) &&
    (!s.ruilverzoek || v.ruilverzoek) && v.verzetTotEnMet.isSome && v.verzetTotEnMet == aangekondigd.bind (titel7VerzetTotEnMet · grensVerzetmaanden)

/-- **Wie de verklaring leest, weet wat er nog loopt.** Het verzet loopt nog tot en met 1 december, er is om geld of om een andere ruilverhouding gevraagd. Is het geld al betaald, dan hoeft het verzoek er niet in; een verzoek over de ruilverhouding
altijd. -/
theorem art2_333i_lid3_5_verklaring : let a := some (Datum.nr ⟨2026, 9, 1⟩); let v : Grensverklaring := ⟨true, true, true, true, some (Datum.nr ⟨2026, 12, 1⟩), true⟩; let alles : Grensverzoekenstand := ⟨true, true, true, true⟩
    v.volledig alles a = true ∧ { v with vormvoorschriftenBesluiten := false }.volledig alles a = false ∧ { v with overigeVoorschriften := false }.volledig alles a = false ∧ { v with uittreedverzoek := false }.volledig alles a = false ∧
    { v with deskundigenverzoek := false }.volledig alles a = false ∧ { v with ruilverzoek := false }.volledig alles a = false ∧ { v with verzetTotEnMet := some (Datum.nr ⟨2026, 10, 1⟩) }.volledig alles a = false ∧
    { v with verzetTotEnMet := none }.volledig alles a = false ∧ { v with verzetTotEnMet := none }.volledig alles none = false ∧ { v with uittreedverzoek := false, deskundigenverzoek := false }.volledig { alles with verkrijgerVoldoet := false } a = true ∧
    { v with ruilverzoek := false }.volledig { alles with verkrijgerVoldoet := false } a = false := by decide +kernel

/-- Art. 2:333i lid 3, tweede zin: loopt de procedure over medezeggenschap (art. 2:333k lid 3), dan kijkt de notaris naar "de vermelding … dat de procedure … van start is gegaan". Zien alle vergaderingen van onderhandelen af (art. 2:333k lid 12),
dan is die vermelding niet "van toepassing" (`procedureNodig` is dan `false`). Of de procedure echt begon, zegt `Grensmedezeggenschap.begonnen`. -/
@[artikel "2:333i" 3]
def grensMedezeggenschapVermeld (procedureNodig vermeld : Bool) : Bool := !procedureNodig || vermeld

/-- Art. 2:333i lid 10: de verklaring ligt bij het handelsregister, en de beheerder deelde haar met het register van elke lidstaat waar een verkrijger wordt ingeschreven. -/
@[artikel "2:333i" 10]
def grensVerklaringGedeeld (neergelegdOp : Option Dag) (lidstaten gedeeldMet : List String) : Bool := neergelegdOp.isSome && lidstaten.all gedeeldMet.contains

/-- **De verklaring moet de grens over.** Neerleggen in Nederland is niet genoeg; ook het Duitse register moet haar krijgen. Ontbreekt bij een lopende procedure over medezeggenschap de vermelding dat die is begonnen, dan klopt de aanvraag niet. -/
theorem art2_333i_lid3_10_delen : grensVerklaringGedeeld (some 5) ["Duitsland"] ["Duitsland"] = true ∧ grensVerklaringGedeeld (some 5) ["Duitsland"] [] = false ∧ grensVerklaringGedeeld none ["Duitsland"] ["Duitsland"] = false ∧
    grensVerklaringGedeeld (some 5) ["Duitsland", "Frankrijk"] ["Duitsland"] = false ∧ grensMedezeggenschapVermeld true false = false ∧ grensMedezeggenschapVermeld true true = true ∧ grensMedezeggenschapVermeld false false = true := by decide

/-! ## Een vennootschap komt binnen (art. 2:333ia) -/

/-- Een attest over een vennootschap uit een andere lidstaat. -/
@[artikel "2:333ia" 1]
structure Grensattest where
  vennootschap : Nat
  /-- "door de bevoegde instantie of instanties" afgegeven, van een lidstaat van de Europese Unie of de Europese Economische Ruimte. -/
  doorBevoegdeInstantie : Bool
  lidstaatEuOfEer : Bool
  /-- De notaris vroeg het "bij het handelsregister" op. -/
  viaHandelsregister : Bool
  deriving DecidableEq, Repr

/-- Art. 2:333ia lid 1, tweede en derde zin: het attest is "afdoend bewijs" dat bij deze vennootschap in haar eigen lidstaat alles goed is gegaan. De notaris toetst dat niet opnieuw. -/
@[artikel "2:333ia" 1]
def grensAttestBewijst (attesten : List Grensattest) (vennootschap : Nat) : Bool := attesten.any fun a => a.vennootschap == vennootschap && a.doorBevoegdeInstantie && a.lidstaatEuOfEer && a.viaHandelsregister

/-- De verklaring van de notaris bij een Nederlandse verkrijger. -/
@[artikel "2:333ia" 1]
structure Grensontvangstverklaring where
  /-- De twee delen die ook art. 2:318 lid 2 kent, en of zij aan de voet van de akte staat. -/
  basis : Titel7Notarisverklaring
  /-- "deze vennootschap voldoet aan de voorschriften voor oprichting van een vennootschap naar Nederlands recht". -/
  oprichting : Bool
  /-- "de regelingen met betrekking tot medezeggenschap zijn vastgesteld overeenkomstig artikel 333k". -/
  medezeggenschap : Bool
  deriving DecidableEq, Repr

/-- Art. 2:333ia lid 1, eerste zin: de verklaring is volledig. `nieuw`: er wordt een vennootschap opgericht; `medezeggenschapNodig`: er zijn regelingen vast te stellen. -/
@[artikel "2:333ia" 1]
def Grensontvangstverklaring.volledig (v : Grensontvangstverklaring) (nieuw medezeggenschapNodig : Bool) : Bool := v.basis.volledig && (!nieuw || v.oprichting) && (!medezeggenschapNodig || v.medezeggenschap)

/-- Wat een vennootschap de notaris over haar instemming geeft. -/
@[artikel "2:333ia" 2]
inductive Grensinstemmingsstuk where
  | besluitVergadering
  /-- "het door elke fuserende vennootschap overeenkomstig de nationale wetgeving goedgekeurde fusievoorstel". -/
  | goedgekeurdVoorstel
  deriving DecidableEq, Repr

/-- Art. 2:333ia lid 2: de vennootschap deelde het goede stuk: het besluit van haar vergadering, of als die niet hoefde te besluiten het goedgekeurde voorstel. -/
@[artikel "2:333ia" 2]
def grensInstemmingGedeeld (vergaderingNodig : Bool) (gegeven : List Grensinstemmingsstuk) : Bool := gegeven.contains (if vergaderingNodig then .besluitVergadering else .goedgekeurdVoorstel)

/-- **Een attest uit Zwitserland bewijst niets, en een attest dat de vennootschap zelf meebrengt ook niet.** Het moet via het handelsregister komen, over de goede vennootschap. -/
theorem art2_333ia_lid1_attest : let a : Grensattest := ⟨2, true, true, true⟩
    grensAttestBewijst [a] 2 = true ∧ grensAttestBewijst [a] 3 = false ∧ grensAttestBewijst [] 2 = false ∧ grensAttestBewijst [{ a with lidstaatEuOfEer := false }] 2 = false ∧ grensAttestBewijst [{ a with viaHandelsregister := false }] 2 = false ∧
    grensAttestBewijst [{ a with doorBevoegdeInstantie := false }] 2 = false := by decide

/-- **Wordt er een nieuwe vennootschap opgericht, dan verklaart de notaris ook dat die oprichting klopt**, en zo nodig dat de medezeggenschap is geregeld. Hoefde de vergadering niet te besluiten, dan is het goedgekeurde voorstel genoeg. -/
theorem art2_333ia_lid1_2_verklaring : let v : Grensontvangstverklaring := ⟨⟨true, true, true⟩, true, true⟩
    v.volledig true true = true ∧ { v with oprichting := false }.volledig true true = false ∧ { v with oprichting := false }.volledig false true = true ∧ { v with medezeggenschap := false }.volledig true true = false ∧
    { v with medezeggenschap := false }.volledig true false = true ∧ { v with basis := { v.basis with aanDeVoetVanDeAkte := false } }.volledig false false = false ∧ { v with basis := { v.basis with vormvoorschriftenBesluiten := false } }.volledig false false = false ∧
    { v with basis := { v.basis with overigeVoorschriften := false } }.volledig false false = false ∧
    grensInstemmingGedeeld true [.besluitVergadering] = true ∧ grensInstemmingGedeeld true [.goedgekeurdVoorstel] = false ∧ grensInstemmingGedeeld false [.goedgekeurdVoorstel] = true ∧ grensInstemmingGedeeld false [.besluitVergadering] = false := by decide

/-! ## De registers (art. 2:333j) -/

/-- Wat het register over een vennootschap noteert. -/
@[artikel "2:333j" 2, artikel "2:333j" 3]
inductive Grensregistergegeven where
  | inschrijvingsnummer | naam | rechtsvorm
  deriving DecidableEq, Repr

/-- Wat een beheerder over de fusie in zijn register schrijft. -/
@[artikel "2:333j" 2, artikel "2:333j" 3]
structure Grensregisterregel where
  /-- Dat de registratie of doorhaling "het gevolg is van een grensoverschrijdende fusie". -/
  oorzaak : Bool
  /-- De dag van de registratie (lid 2) of van de doorhaling (lid 3). -/
  datum : Option Dag
  gegevens : List (Nat × Grensregistergegeven)
  deriving DecidableEq, Repr

/-- Art. 2:333j lid 2 en 3: de regel is volledig: de oorzaak, de goede datum, en van elke verdwijnende en verkrijgende vennootschap het nummer, de naam en de rechtsvorm. `gebeurdOp`: de dag van de registratie of doorhaling. -/
@[artikel "2:333j" 2, artikel "2:333j" 3]
def Grensregisterregel.volledig (r : Grensregisterregel) (gebeurdOp : Dag) (vennootschappen : List Nat) : Bool :=
  r.oorzaak && r.datum == some gebeurdOp && vennootschappen.all fun n => [Grensregistergegeven.inschrijvingsnummer, .naam, .rechtsvorm].all fun g => r.gegevens.contains (n, g)

/-- Wat er voor één verdwijnende vennootschap gebeurt. `onverwijld` is telkens een oordeel. -/
@[artikel "2:333j" 1]
structure Grensdoorhaling where
  vennootschap : Nat
  /-- De mededeling aan het register waar zij staat. -/
  meegedeeldOp : Option Dag
  meegedeeldOnverwijld : Bool
  doorgehaaldOp : Option Dag
  doorgehaaldOnverwijld : Bool
  deriving DecidableEq, Repr

/-- Art. 2:333j lid 1: wat er in de registers na elkaar gebeurt. -/
@[artikel "2:333j" 1]
structure Grensregistergang where
  ingeschrevenOp : Dag
  doorhalingen : List Grensdoorhaling
  deriving DecidableEq, Repr

/-- Art. 2:333j lid 1: eerst de inschrijving van de fusie, dan de mededeling "aan de registers waar de verdwijnende vennootschappen staan ingeschreven", en pas "na ontvangst" daarvan de doorhaling. Dat geldt voor elke verdwijnende vennootschap. -/
@[artikel "2:333j" 1]
def Grensregistergang.inOrde (r : Grensregistergang) (verdwijnend : List Nat) : Bool := verdwijnend.all fun n => r.doorhalingen.any fun x =>
  x.vennootschap == n && x.meegedeeldOp.any fun m => decide (r.ingeschrevenOp ≤ m) && x.meegedeeldOnverwijld && x.doorgehaaldOp.any fun d => decide (m ≤ d) && x.doorgehaaldOnverwijld

/-- **Niemand verdwijnt uit het register voordat de verkrijger er staat, en niemand wordt vergeten.** Verdwijnen er twee vennootschappen, dan moeten beide registers het horen. Elk register zegt daarna dat het door een fusie over de grens komt, met alle nummers, namen en rechtsvormen. -/
theorem art2_333j_volgorde : let k : Grensdoorhaling := ⟨2, some 10, true, some 11, true⟩; let ok (k : Grensdoorhaling) := (Grensregistergang.mk 10 [k]).inOrde [2]; let g := [1, 2].flatMap fun n => [(n, Grensregistergegeven.inschrijvingsnummer), (n, .naam), (n, .rechtsvorm)]; let x : Grensregisterregel := ⟨true, some 11, g⟩
    ok k = true ∧ ok { k with meegedeeldOp := none } = false ∧ ok { k with meegedeeldOp := some 9 } = false ∧ ok { k with doorgehaaldOp := some 9 } = false ∧ ok { k with doorgehaaldOp := none } = false ∧
    ok { k with meegedeeldOnverwijld := false } = false ∧ ok { k with doorgehaaldOnverwijld := false } = false ∧ (Grensregistergang.mk 10 [k]).inOrde [2, 3] = false ∧ (Grensregistergang.mk 10 [k, { k with vennootschap := 3 }]).inOrde [2, 3] = true ∧
    x.volledig 11 [1, 2] = true ∧ x.volledig 12 [1, 2] = false ∧ { x with oorzaak := false }.volledig 11 [1, 2] = false ∧ g.all (fun y => { x with gegevens := g.filter (· != y) }.volledig 11 [1, 2] == false) = true := by decide

end Wetgeving.BurgerlijkWetboek
