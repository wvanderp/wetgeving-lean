import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvBestuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnverschuldigdeBetaling

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 5: de beloning van bestuurders (art. 2:135–2:135b en 2:145)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Beleid en vaststelling (art. 2:135 en 2:135a) -/

/-- Art. 2:135 lid 1, 2:135a lid 1, 2:135b lid 1, 2:145 lid 2 en 2:167 lid 1: de strengere regels voor een beursvennootschap gelden, behalve voor een beleggingsmaatschappij met veranderlijk kapitaal. -/
@[artikel "2:135" 1, artikel "2:135a" 1, artikel "2:135b" 1, artikel "2:145" 2, artikel "2:167" 1]
def beursregels (n : Notering) (fonds : Option Beleggingsfonds) : Bool := n.beurs && !fonds.any (·.veranderlijkKapitaal)

/-- Een onderwerp van het bezoldigingsbeleid, naar de letters van art. 2:135a lid 6. -/
@[artikel "2:135a" 6]
inductive Beleidsonderwerp where
  /-- a: de bijdrage aan strategie, langetermijnbelangen en duurzaamheid. -/ | bijdrageStrategie
  /-- b: vaste en variabele onderdelen met hun aandeel. -/ | onderdelen
  /-- c: loon en arbeidsvoorwaarden van de werknemers. -/ | loonWerknemers
  /-- d: identiteit en missie, de beloningsverhoudingen en het maatschappelijk draagvlak. -/ | verhoudingenEnDraagvlak
  /-- e: bij variabele beloning: doelen, meetmethoden, termijn en terugvordering. -/ | variabel
  /-- f: bij aandelen: looptijd, houdperiode en bijdrage aan de strategie. -/ | aandelen
  /-- g: contractduur, opzegtermijn, pensioen en vertrekvergoeding. -/ | contracten
  /-- h: het besluitvormingsproces. -/ | besluitvorming
  /-- i: bij herziening: de wijzigingen, en hoe met stemmingen en standpunten is omgegaan. -/ | herziening
  deriving DecidableEq, Repr

/-- Art. 2:135a lid 6: de onderwerpen die er in dit geval in moeten staan. -/
@[artikel "2:135a" 6]
def Beleidsonderwerp.verplicht (kentVariabel kentAandelen herzien : Bool) : List Beleidsonderwerp :=
  [.bijdrageStrategie, .onderdelen, .loonWerknemers, .verhoudingenEnDraagvlak, .contracten, .besluitvorming] ++ (if kentVariabel then [Beleidsonderwerp.variabel] else []) ++ (if kentAandelen then [Beleidsonderwerp.aandelen] else []) ++
    if herzien then [Beleidsonderwerp.herziening] else []

/-- Een voorstel voor het bezoldigingsbeleid aan de algemene vergadering. -/
@[artikel "2:135" 1, artikel "2:135a" 2, artikel "2:135a" 3]
structure Beleidsvoorstel where
  raad : Raadsstandpunt
  /-- Bij een beursvennootschap brengt de ondernemingsraad advies uit; `some b`: het is (deels) niet gevolgd, met of zonder schriftelijke onderbouwing. -/
  adviesNietGevolgd : Option Bool := none
  duidelijkEnBegrijpelijk : Bool := true
  onderwerpen : List Beleidsonderwerp := []
  kentVariabel : Bool := false
  kentAandelen : Bool := false
  herzien : Bool := false
  /-- Buiten de beurs: de onderwerpen van art. 2:383c–2:383e komen aan de orde. -/
  onderwerpenArt383 : Bool := false
  stemming : Stemming
  /-- De statuten vragen bij een beursvennootschap een lagere meerderheid dan drie vierde: (teller, noemer). -/
  lagereMeerderheid : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- Art. 2:135a lid 2: de meerderheid bij een beursvennootschap: drie vierde van de uitgebrachte stemmen, of een lagere uit de statuten, maar altijd een volstrekte meerderheid. -/
@[artikel "2:135a" 2]
def Beleidsvoorstel.beursmeerderheid (b : Beleidsvoorstel) : Bool :=
  let (t, n) := b.lagereMeerderheid.getD (3, 4)
  b.stemming.volstrekt && (decide (t * b.stemming.uitgebracht ≤ n * b.stemming.voor) || decide (3 * b.stemming.uitgebracht ≤ 4 * b.stemming.voor))

/-- Art. 2:135 lid 1 en 2 en 2:135a lid 2, 3 en 6: het beleid is vastgesteld door de algemene vergadering. -/
@[artikel "2:135" 1, artikel "2:135" 2, artikel "2:135a" 2, artikel "2:135a" 3, artikel "2:135a" 6]
def Beleidsvoorstel.vastgesteld (b : Beleidsvoorstel) (beurs : Bool) : Bool :=
  b.raad.magNaarVergadering && if beurs then
    b.adviesNietGevolgd.getD true && b.duidelijkEnBegrijpelijk && (Beleidsonderwerp.verplicht b.kentVariabel b.kentAandelen b.herzien).all b.onderwerpen.contains && b.beursmeerderheid
  else b.onderwerpenArt383 && b.stemming.volstrekt

/-- **Aandeelhouders van een beursfonds moeten met drie vierde ja zeggen tegen het loon van de top.** Zeventig procent is te weinig, en dan blijft het oude beleid gelden. Bij een gewone nv is de helft plus één genoeg. -/
theorem art2_135a_drieVierde : let s : Stemming := { voor := 75, uitgebracht := 100 }; let zes : List Beleidsonderwerp := [.bijdrageStrategie, .onderdelen, .loonWerknemers, .verhoudingenEnDraagvlak, .contracten, .besluitvorming]
    let b : Beleidsvoorstel := { raad := { eigenRaad := false }, onderwerpen := zes, stemming := s }
    b.vastgesteld true = true ∧ ({ b with stemming := { s with voor := 74 } } : Beleidsvoorstel).vastgesteld true = false ∧ ({ b with stemming := { s with voor := 60 }, lagereMeerderheid := some (3, 5) } : Beleidsvoorstel).vastgesteld true = true ∧
    ({ b with stemming := { s with voor := 59 }, lagereMeerderheid := some (3, 5) } : Beleidsvoorstel).vastgesteld true = false ∧ ({ b with stemming := { s with voor := 50 }, lagereMeerderheid := some (1, 3) } : Beleidsvoorstel).vastgesteld true = false ∧
    ({ b with lagereMeerderheid := some (9, 10) } : Beleidsvoorstel).vastgesteld true = true ∧ ({ b with onderwerpenArt383 := true, stemming := { s with voor := 51 } } : Beleidsvoorstel).vastgesteld false = true ∧ b.vastgesteld false = false ∧
    ({ b with onderwerpenArt383 := true, stemming := { s with voor := 50 } } : Beleidsvoorstel).vastgesteld false = false ∧ ({ b with adviesNietGevolgd := some false } : Beleidsvoorstel).vastgesteld true = false ∧ ({ b with adviesNietGevolgd := some true } : Beleidsvoorstel).vastgesteld true = true ∧
    ({ b with raad := { eigenRaad := true } } : Beleidsvoorstel).vastgesteld true = false ∧ ({ b with kentVariabel := true } : Beleidsvoorstel).vastgesteld true = false ∧ ({ b with kentAandelen := true } : Beleidsvoorstel).vastgesteld true = false ∧ ({ b with herzien := true } : Beleidsvoorstel).vastgesteld true = false ∧
    ({ b with onderwerpen := zes.tail } : Beleidsvoorstel).vastgesteld true = false ∧ ({ b with duidelijkEnBegrijpelijk := false } : Beleidsvoorstel).vastgesteld true = false ∧
    beursregels .gereglementeerdeMarkt none = true ∧ beursregels .gereglementeerdeMarkt (some {}) = false ∧ beursregels .multilateraleHandelsfaciliteit none = false ∧ beursregels .gereglementeerdeMarkt (some { inStatuten := false }) = true := by decide

/-- Welk beleid op een dag geldt. -/
@[artikel "2:135" 9, artikel "2:135a" 2, artikel "2:135a" 4]
inductive Beloningsgrondslag where
  | vastgesteldBeleid
  /-- Art. 2:135 lid 9: het bestaande beleid of de bestaande praktijk; aan de volgende vergadering wordt een herzien beleid voorgelegd. -/
  | bestaandBeleidOfPraktijk
  /-- Art. 2:135a lid 4: tijdelijk afwijken wegens uitzonderlijke omstandigheden. -/
  | tijdelijkeAfwijking
  deriving DecidableEq, Repr

/-- Art. 2:135a lid 5: uitzonderlijke omstandigheden: de afwijking is noodzakelijk voor de langetermijnbelangen en duurzaamheid van de vennootschap als geheel, of voor haar levensvatbaarheid. -/
@[artikel "2:135a" 5]
def art2_135a_uitzonderlijk (noodzakelijkVoorLangeTermijn noodzakelijkVoorVoortbestaan : Bool) : Bool := noodzakelijkVoorLangeTermijn || noodzakelijkVoorVoortbestaan

/-- Art. 2:135 lid 9 en 2:135a lid 4: waarop de beloning steunt. Afwijken kan alleen in uitzonderlijke omstandigheden, op de onderdelen en met de procedure die het beleid zelf noemt. -/
@[artikel "2:135" 9, artikel "2:135a" 4]
def beloningsgrondslag (nieuwBeleidVastgesteld uitzonderlijk volgensProcedureEnOnderdelenVanBeleid : Bool) : Beloningsgrondslag :=
  if uitzonderlijk && volgensProcedureEnOnderdelenVanBeleid then .tijdelijkeAfwijking else if nieuwBeleidVastgesteld then .vastgesteldBeleid else .bestaandBeleidOfPraktijk

/-- Art. 2:135a lid 2: het beleid moet op deze dag opnieuw aan de vergadering zijn voorgelegd: ten minste elke vier jaar. -/
@[artikel "2:135a" 2]
def art2_135a_opnieuwVoorleggen (vastgesteld op : Dag) : Bool := decide (Kalender.jarenLater vastgesteld 4 < op)

/-- Art. 2:135a lid 7 en 2:135b lid 6: wat op de website staat. Het beleid met datum en uitslag zolang het geldt; het verslag tien jaar, en daarna alleen zonder persoonsgegevens. -/
@[artikel "2:135a" 7, artikel "2:135b" 6]
def art2_135b_metPersoonsgegevens (gepubliceerd op : Dag) : Bool := decide (gepubliceerd ≤ op ∧ op ≤ Kalender.jarenLater gepubliceerd 10)

/-- Art. 2:135a lid 7: het beleid is goed gepubliceerd. -/
@[artikel "2:135a" 7]
def art2_135a_lid7_gepubliceerd (onverwijldOpWebsite metDatumEnUitslag nogToegankelijkZolangHetGeldt : Bool) : Bool := onverwijldOpWebsite && metDatumEnUitslag && nogToegankelijkZolangHetGeldt

/-- **Een talent willen houden is op zich niet uitzonderlijk genoeg om van het beleid af te wijken**, een dreigend faillissement wel. Zegt de vergadering nee, dan gaat de betaling door zoals zij was. -/
theorem art2_135a_afwijken : beloningsgrondslag true (art2_135a_uitzonderlijk false false) true = .vastgesteldBeleid ∧ beloningsgrondslag true (art2_135a_uitzonderlijk false true) true = .tijdelijkeAfwijking ∧ beloningsgrondslag true (art2_135a_uitzonderlijk true false) false = .vastgesteldBeleid ∧
    beloningsgrondslag false (art2_135a_uitzonderlijk false false) true = .bestaandBeleidOfPraktijk ∧ art2_135a_opnieuwVoorleggen (Datum.nr ⟨2022, 5, 1⟩) (Datum.nr ⟨2026, 5, 1⟩) = false ∧ art2_135a_opnieuwVoorleggen (Datum.nr ⟨2022, 5, 1⟩) (Datum.nr ⟨2026, 5, 2⟩) = true ∧
    art2_135a_uitzonderlijk true false = true ∧ art2_135b_metPersoonsgegevens (Datum.nr ⟨2016, 5, 1⟩) (Datum.nr ⟨2026, 5, 1⟩) = true ∧ art2_135b_metPersoonsgegevens (Datum.nr ⟨2016, 5, 1⟩) (Datum.nr ⟨2026, 5, 2⟩) = false ∧
    art2_135b_metPersoonsgegevens 5 4 = false ∧ art2_135a_lid7_gepubliceerd true false true = false ∧ art2_135a_lid7_gepubliceerd true true true = true ∧ art2_135a_lid7_gepubliceerd false true true = false ∧ art2_135a_lid7_gepubliceerd true true false = false := by decide +kernel

/-! ## De beloning zelf en bonussen (art. 2:135 lid 4–8) -/

/-- De vaststelling van de beloning van een bestuurder. -/
@[artikel "2:135" 4, artikel "2:135" 5]
structure Beloningsbesluit where
  door : Vennootschapsorgaan
  /-- De statuten wijzen dit orgaan aan. -/
  aangewezen : Bool := false
  binnenBeleid : Bool := true
  /-- Lid 5: in aandelen of opties; `some b`: een voorstel met aantal en criteria is door de algemene vergadering al dan niet goedgekeurd. -/
  aandelenregeling : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:135 lid 4 en 5: het besluit is intern in orde. Het ontbreken van de goedkeuring van een aandelenregeling raakt de nv naar buiten niet (`zonderGoedkeuring`). -/
@[artikel "2:135" 4, artikel "2:135" 5]
def Beloningsbesluit.inOrde (b : Beloningsbesluit) : Bool :=
  b.binnenBeleid && (b.door == .algemeneVergadering || (b.aangewezen && b.door.orgaan && (zonderGoedkeuring b.aandelenregeling.isSome (b.aandelenregeling.getD false) true).1))

/-- Een onderdeel van de beloning. -/
@[artikel "2:135" 6]
inductive Beloningsdeel where
  | vast
  /-- Het niet vaste deel dat afhangt van doelen of omstandigheden. -/
  | bonus
  deriving DecidableEq, Repr

/-- Art. 2:135 lid 6: wat wordt uitbetaald: een bonus kan worden verlaagd tot een passende hoogte als uitkeren naar redelijkheid en billijkheid onaanvaardbaar zou zijn. -/
@[artikel "2:135" 6]
def Beloningsdeel.uitbetaling (d : Beloningsdeel) (bedrag : Nat) (onaanvaardbaar : Bool) (passend : Nat) : Nat := if d == .bonus && onaanvaardbaar then min bedrag passend else bedrag

/-- Wie een te hoge bonus namens de nv terugvordert. -/
@[artikel "2:135" 8]
inductive Terugvorderaar where
  | vennootschap | raadVanCommissarissen
  /-- Alleen als de taken zijn verdeeld (art. 2:129a). -/
  | nietUitvoerendeBestuurders (takenVerdeeld : Bool)
  /-- Aangewezen door de algemene vergadering. -/
  | bijzondereVertegenwoordiger
  | aandeelhouder
  deriving DecidableEq, Repr

/-- Art. 2:135 lid 8: hij kan de vordering instellen. -/
@[artikel "2:135" 8]
def Terugvorderaar.bevoegd : Terugvorderaar → Bool
  | .aandeelhouder => false
  | .nietUitvoerendeBestuurders t => t
  | _ => true

/-- Art. 2:135 lid 8: wat van een uitbetaalde bonus terug moet: wat steunt op onjuiste informatie over de doelen of omstandigheden. De regels over onverschuldigde betaling (Boek 6) gelden mee. -/
@[artikel "2:135" 8]
def art2_135_lid8_terug (d : Beloningsdeel) (uitbetaald bijJuisteInformatie : Nat) : Nat := if d == .bonus then uitbetaald - bijJuisteInformatie else 0

/-- **Bleken de cijfers mooier dan de waarheid, dan moet de bonus terug voor zover hij te hoog was; het vaste loon blijft.** De commissarissen kunnen dat eisen als het bestuur het niet doet, een losse aandeelhouder niet. -/
theorem art2_135_bonus : art2_135_lid8_terug .bonus 100 30 = 70 ∧ art2_135_lid8_terug .vast 100 30 = 0 ∧ art2_135_lid8_terug .bonus 30 100 = 0 ∧ Beloningsdeel.bonus.uitbetaling 100 true 20 = 20 ∧ Beloningsdeel.vast.uitbetaling 100 true 20 = 100 ∧
    Beloningsdeel.bonus.uitbetaling 100 false 20 = 100 ∧ Beloningsdeel.bonus.uitbetaling 100 true 200 = 100 ∧ Terugvorderaar.raadVanCommissarissen.bevoegd = true ∧ Terugvorderaar.aandeelhouder.bevoegd = false ∧ (Terugvorderaar.nietUitvoerendeBestuurders false).bevoegd = false ∧
    (Terugvorderaar.nietUitvoerendeBestuurders true).bevoegd = true ∧ Terugvorderaar.bijzondereVertegenwoordiger.bevoegd = true ∧ Terugvorderaar.vennootschap.bevoegd = true := by decide

/-- **Commissarissen mogen het loon bepalen als de statuten dat zeggen, maar geen aandelen weggeven zonder de aandeelhouders.** De ondernemingsraad kan het niet krijgen, want die is geen orgaan van de vennootschap. -/
theorem art2_135_aandelen : Beloningsbesluit.inOrde { door := .algemeneVergadering, aandelenregeling := some false } = true ∧ Beloningsbesluit.inOrde { door := .raadVanCommissarissen } = false ∧ Beloningsbesluit.inOrde { door := .raadVanCommissarissen, aangewezen := true } = true ∧
    Beloningsbesluit.inOrde { door := .raadVanCommissarissen, aangewezen := true, aandelenregeling := some false } = false ∧ Beloningsbesluit.inOrde { door := .raadVanCommissarissen, aangewezen := true, aandelenregeling := some true } = true ∧
    Beloningsbesluit.inOrde { door := .buitenstaander, aangewezen := true } = false ∧ Beloningsbesluit.inOrde { door := .algemeneVergadering, binnenBeleid := false } = false := by decide

/-! ## Het bezoldigingsverslag (art. 2:135b) -/

/-- Een onderwerp van het verslag per bestuurder, naar de letters van art. 2:135b lid 3. -/
@[artikel "2:135b" 3]
inductive Verslagonderwerp where
  /-- a -/ | totaalPerOnderdeel
  /-- b -/ | aandeelVastEnVariabel
  /-- c -/ | strooktMetBeleid
  /-- d -/ | toepassingDoelen
  /-- e: de ontwikkeling over ten minste vijf boekjaren naast die van de prestaties en van het gemiddelde loon. -/ | ontwikkelingVijfJaar
  /-- f: wat dochters of geconsolideerde maatschappijen betaalden. -/ | vanDochters
  /-- g -/ | aandelenEnOpties
  /-- h -/ | terugvordering
  /-- i -/ | afwijkingBesluitvorming
  /-- j -/ | afwijkingBeleid
  /-- k: wat art. 2:383c–2:383e verder vraagt. -/ | gegevensArt383
  deriving DecidableEq, Repr

/-- Art. 2:135b lid 3: moet het erin? `doetZichVoor`: er zijn dochters, een terugvordering of een afwijking. -/
@[artikel "2:135b" 3]
def Verslagonderwerp.verplicht (doetZichVoor : Verslagonderwerp → Bool) (o : Verslagonderwerp) : Bool := match o with
  | .vanDochters | .terugvordering | .afwijkingBesluitvorming | .afwijkingBeleid => doetZichVoor o
  | _ => true

/-- Het bezoldigingsverslag. -/
@[artikel "2:135b" 1, artikel "2:135b" 2, artikel "2:135b" 5, artikel "2:135b" 7]
structure Bezoldigingsverslag where
  onderwerpen : List Verslagonderwerp
  /-- Lid 2: hoe met de vorige stemming rekening is gehouden. -/
  reactieOpVorigeStemming : Bool := true
  /-- Lid 5: het noemt gegevens over de gezinssituatie. -/
  noemtGezinssituatie : Bool := false
  /-- Lid 7: een accountant van art. 2:393 controleerde of alles erin staat. -/
  gecontroleerdDoor : Option Controleur := some .registeraccountant
  deriving DecidableEq, Repr

/-- Art. 2:135b lid 1–3, 5 en 7: het verslag voldoet. -/
@[artikel "2:135b" 1, artikel "2:135b" 2, artikel "2:135b" 3, artikel "2:135b" 5, artikel "2:135b" 7]
def Bezoldigingsverslag.voldoet (v : Bezoldigingsverslag) (doetZichVoor : Verslagonderwerp → Bool) : Bool :=
  ([Verslagonderwerp.totaalPerOnderdeel, .aandeelVastEnVariabel, .strooktMetBeleid, .toepassingDoelen, .ontwikkelingVijfJaar, .vanDochters, .aandelenEnOpties, .terugvordering, .afwijkingBesluitvorming, .afwijkingBeleid, .gegevensArt383].all fun o =>
    !o.verplicht doetZichVoor || v.onderwerpen.contains o) && v.reactieOpVorigeStemming && !v.noemtGezinssituatie && v.gecontroleerdDoor.any (·.bevoegd)

/-- Art. 2:135b lid 2: de stem over het verslag bindt de nv: zij is adviserend. Alleen de stem over het beleid telt echt. -/
@[artikel "2:135b" 2]
def art2_135b_stemBindt (overVerslag : Bool) : Bool := !overVerslag

/-- Art. 2:135b lid 4: persoonsgegevens van bestuurders mogen voor dit doel in het verslag worden gebruikt. -/
@[artikel "2:135b" 4]
def art2_135b_lid4_doel (transparantieVoorVerantwoording : Bool) : Bool := transparantieVoorVerantwoording

/-- **Aandeelhouders mogen het loonverslag afkeuren, maar er verandert niets door**, behalve dat de nv volgend jaar moet uitleggen wat zij ermee deed. Over de kinderen van de topman hoort er niets in. -/
theorem art2_135b_verslag : let zeven : List Verslagonderwerp := [.totaalPerOnderdeel, .aandeelVastEnVariabel, .strooktMetBeleid, .toepassingDoelen, .ontwikkelingVijfJaar, .aandelenEnOpties, .gegevensArt383]
    let v : Bezoldigingsverslag := { onderwerpen := zeven }
    v.voldoet (fun _ => false) = true ∧ v.voldoet (· == .terugvordering) = false ∧ v.voldoet (· == .vanDochters) = false ∧ v.voldoet (· == .afwijkingBeleid) = false ∧ v.voldoet (· == .afwijkingBesluitvorming) = false ∧
    ({ v with onderwerpen := zeven.erase .ontwikkelingVijfJaar } : Bezoldigingsverslag).voldoet (fun _ => false) = false ∧ ({ v with noemtGezinssituatie := true } : Bezoldigingsverslag).voldoet (fun _ => false) = false ∧
    ({ v with reactieOpVorigeStemming := false } : Bezoldigingsverslag).voldoet (fun _ => false) = false ∧ ({ v with gecontroleerdDoor := some .ander } : Bezoldigingsverslag).voldoet (fun _ => false) = false ∧ ({ v with gecontroleerdDoor := none } : Bezoldigingsverslag).voldoet (fun _ => false) = false ∧
    art2_135b_stemBindt true = false ∧ art2_135b_stemBindt false = true ∧ art2_135b_lid4_doel false = false := by decide

/-- Art. 2:145: wie de commissarissen beloont, en of de regels voor beleid en verslag van een beursvennootschap ook voor hen gelden. -/
@[artikel "2:145" 1, artikel "2:145" 2]
def art2_145_commissarissen (door : Vennootschapsorgaan) (n : Notering) (fonds : Option Beleggingsfonds) : Bool × Bool := (door == .algemeneVergadering, beursregels n fonds)

/-- **Commissarissen kunnen nooit hun eigen loon bepalen**: dat doet alleen de algemene vergadering, ook als de statuten het loon van het bestuur aan hen overlaten. -/
theorem art2_145_eigenLoon : art2_145_commissarissen .raadVanCommissarissen .geen none = (false, false) ∧ art2_145_commissarissen .algemeneVergadering .gereglementeerdeMarkt none = (true, true) ∧
    Beloningsbesluit.inOrde { door := .raadVanCommissarissen, aangewezen := true } = true := by decide

/-- Op de dag van publicatie staat de naam er al bij. -/
theorem art2_135b_eersteDag (d : Dag) (h : d ≤ Kalender.jarenLater d 10) : art2_135b_metPersoonsgegevens d d = true := by simp [art2_135b_metPersoonsgegevens, h]

end Wetgeving.BurgerlijkWetboek
