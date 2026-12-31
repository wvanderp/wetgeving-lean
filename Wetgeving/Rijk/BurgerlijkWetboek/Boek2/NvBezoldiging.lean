import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvBestuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnverschuldigdeBetaling

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 5: de beloning van bestuurders (art. 2:135–2:135b en 2:145)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Beleid en vaststelling (art. 2:135 en 2:135a) -/

/-- Art. 2:135 lid 1, 2:135a lid 1, 2:135b lid 1, 2:145 lid 2 en 2:167 lid 1: de strengere regels voor een
beursvennootschap gelden, behalve voor een beleggingsmaatschappij met veranderlijk kapitaal. Art. 2:145 lid 2 noemt die
uitzondering niet zelf; leeskeuze: zij geldt daar ook, omdat art. 2:135a en 2:135b "van overeenkomstige toepassing"
zijn met hun eigen lid 1. -/
@[artikel "2:135" 1, artikel "2:135a" 1, artikel "2:135b" 1, artikel "2:145" 2, artikel "2:167" 1]
def beursregels (n : Notering) (fonds : Option Beleggingsfonds) : Bool := n.beurs && !fonds.any (·.veranderlijkKapitaal)

/-- Een onderwerp van het bezoldigingsbeleid, naar de letters en cijfers van art. 2:135a lid 6. -/
@[artikel "2:135a" 6]
inductive Beleidsonderwerp where
  /-- a: de bijdrage aan strategie, langetermijnbelangen en duurzaamheid. -/ | bijdrageStrategie
  /-- b: vaste en variabele onderdelen met hun aandeel. -/ | onderdelen
  /-- c: loon en arbeidsvoorwaarden van de werknemers. -/ | loonWerknemers
  /-- d, 1°: "de identiteit, missie en waarden". -/ | identiteitMissieWaarden
  /-- d, 2°: de bezoldigingsverhoudingen. -/ | verhoudingen
  /-- d, 3°: het maatschappelijk draagvlak. -/ | draagvlak
  /-- e, 1°: de doelen en hun bijdrage aan de doelstellingen onder a. -/ | doelen
  /-- e, 2°: hoe wordt bepaald of de doelen zijn bereikt. -/ | meetmethoden
  /-- e, 3°: "de eventuele termijn waarop de bezoldiging betaalbaar is". -/ | betaaltermijn
  /-- e, 4°: de mogelijkheid van terugvordering (art. 2:135 lid 8). -/ | mogelijkeTerugvordering
  /-- f, 1°: de resterende looptijd van nog niet uitgeoefende rechten. -/ | looptijdRechten
  /-- f, 2°: hoe lang de aandelen niet mogen worden overgedragen, "voor zover van toepassing". -/ | houdperiode
  /-- f, 3°: de bijdrage aan de doelstelling onder a. -/ | bijdrageAandelen
  /-- g: contractduur, opzegtermijn, pensioen en vervroegd uittreden, beëindiging en de betalingen daarbij. -/ | contracten
  /-- h: het besluitvormingsproces. -/ | besluitvorming
  /-- i, 1°: de belangrijke wijzigingen. -/ | wijzigingen
  /-- i, 2°: hoe met stemmingen en standpunten van aandeelhouders is omgegaan. -/ | reactieOpStemmingen
  deriving DecidableEq, Repr

/-- Wat het beleid kent, voor de onderwerpen die art. 2:135a lid 6 alleen dan vraagt. -/
@[artikel "2:135a" 6]
structure Beleidskenmerken where
  /-- e: "indien de vennootschap variabele bezoldiging toekent". -/
  variabel : Bool := false
  /-- e, 3°: er is een termijn waarop de variabele bezoldiging betaalbaar is. -/
  betaaltermijn : Bool := false
  /-- f: "indien de vennootschap op aandelen gebaseerde bezoldiging toekent". -/
  aandelen : Bool := false
  /-- f, 2°: de aandelen mogen een tijd niet worden overgedragen. -/
  houdperiode : Bool := false
  /-- i: "indien het beleid wordt herzien". -/
  herzien : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:135a lid 6: de onderwerpen die er in dit geval in moeten staan. -/
@[artikel "2:135a" 6]
def Beleidskenmerken.onderwerpen (k : Beleidskenmerken) : List Beleidsonderwerp :=
  [.bijdrageStrategie, .onderdelen, .loonWerknemers, .identiteitMissieWaarden, .verhoudingen, .draagvlak, .contracten, .besluitvorming] ++
    (if k.variabel then [.doelen, .meetmethoden, .mogelijkeTerugvordering] else []) ++
    (if k.variabel && k.betaaltermijn then [.betaaltermijn] else []) ++
    (if k.aandelen then [.looptijdRechten, .bijdrageAandelen] else []) ++
    (if k.aandelen && k.houdperiode then [.houdperiode] else []) ++
    if k.herzien then [.wijzigingen, .reactieOpStemmingen] else []

-- Art. 2:135a lid 3, slot: art. 2:135 lid 3 geldt ook voor het advies: meer raden geven het samen, en een centrale raad alleen.
attribute [artikel "2:135a" 3] Raadsstandpunt.teHoren Radenveld.gezamenlijkStandpunt

/-- Een voorstel voor het bezoldigingsbeleid aan de algemene vergadering. -/
@[artikel "2:135" 1, artikel "2:135a" 2, artikel "2:135a" 3]
structure Beleidsvoorstel where
  raad : Raadsstandpunt
  /-- Bij een beursvennootschap brengt de ondernemingsraad advies uit; `some b`: het is (deels) niet gevolgd, met of zonder schriftelijke onderbouwing. -/
  adviesNietGevolgd : Option Bool := none
  duidelijkEnBegrijpelijk : Bool := true
  onderwerpen : List Beleidsonderwerp := []
  kenmerken : Beleidskenmerken := {}
  /-- Buiten de beurs: de onderwerpen van art. 2:383c–2:383e komen aan de orde. -/
  onderwerpenArt383 : Bool := false
  stemming : Stemming
  /-- De statuten schrijven voor dit besluit een eigen meerderheid voor: (teller, noemer) van de uitgebrachte stemmen. -/
  statutaireMeerderheid : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- Art. 2:135a lid 2 en 2:120 lid 1: de meerderheid voor het beleid. Bij een beursvennootschap drie vierde van de
uitgebrachte stemmen, "tenzij in de statuten een lagere meerderheid is voorgeschreven"; anders een volstrekte. Een
grotere meerderheid uit de statuten geldt altijd (art. 2:120 lid 1: "bij de wet of de statuten … geen grotere
meerderheid"), en minder dan een volstrekte meerderheid kan niet. -/
@[artikel "2:135a" 2, artikel "2:120" 1]
def Beleidsvoorstel.meerderheid (b : Beleidsvoorstel) (beurs : Bool) : Bool :=
  let haalt (e : Nat × Nat) : Bool := decide (e.1 * b.stemming.uitgebracht ≤ e.2 * b.stemming.voor)
  b.stemming.volstrekt && if beurs then haalt (b.statutaireMeerderheid.getD (3, 4)) else b.statutaireMeerderheid.all haalt

/-- Art. 2:135 lid 1 en 2 en 2:135a lid 2, 3 en 6: het beleid is vastgesteld door de algemene vergadering. Buiten de beurs
"tast" het ontbreken van een standpunt van de ondernemingsraad de besluitvorming "niet aan" (art. 2:135 lid 2, slot). Bij een
beursvennootschap is dat lid "niet van toepassing" (art. 2:135a lid 3); daar moet de raad om advies zijn gevraagd. -/
@[artikel "2:135" 1, artikel "2:135" 2, artikel "2:135a" 2, artikel "2:135a" 3, artikel "2:135a" 6]
def Beleidsvoorstel.vastgesteld (b : Beleidsvoorstel) (beurs : Bool) : Bool :=
  if beurs then b.raad.magNaarVergadering && b.adviesNietGevolgd.getD true && b.duidelijkEnBegrijpelijk && b.kenmerken.onderwerpen.all b.onderwerpen.contains && b.meerderheid true
  else b.raad.besluitOnaangetast && b.onderwerpenArt383 && b.meerderheid false

/-- **Aandeelhouders van een beursfonds moeten met drie vierde ja zeggen tegen het loon van de top.** Zeventig procent is te weinig. Bij een gewone nv is de helft plus één genoeg. -/
theorem art2_135a_drieVierde : let s : Stemming := { voor := 75, uitgebracht := 100 }; let vast : List Beleidsonderwerp := [.bijdrageStrategie, .onderdelen, .loonWerknemers, .identiteitMissieWaarden, .verhoudingen, .draagvlak, .contracten, .besluitvorming]
    let b : Beleidsvoorstel := { raad := { eigenRaad := false }, onderwerpen := vast, stemming := s }
    b.vastgesteld true = true ∧
    ({ b with stemming := { s with voor := 74 } } : Beleidsvoorstel).vastgesteld true = false ∧
    ({ b with stemming := { s with voor := 60 }, statutaireMeerderheid := some (3, 5) } : Beleidsvoorstel).vastgesteld true = true ∧
    ({ b with stemming := { s with voor := 59 }, statutaireMeerderheid := some (3, 5) } : Beleidsvoorstel).vastgesteld true = false ∧
    ({ b with stemming := { s with voor := 50 }, statutaireMeerderheid := some (1, 3) } : Beleidsvoorstel).vastgesteld true = false ∧
    ({ b with statutaireMeerderheid := some (9, 10) } : Beleidsvoorstel).vastgesteld true = false ∧
    ({ b with onderwerpenArt383 := true, stemming := { s with voor := 51 } } : Beleidsvoorstel).vastgesteld false = true ∧
    b.vastgesteld false = false ∧
    ({ b with onderwerpenArt383 := true, stemming := { s with voor := 50 } } : Beleidsvoorstel).vastgesteld false = false ∧ ({ b with adviesNietGevolgd := some false } : Beleidsvoorstel).vastgesteld true = false ∧ ({ b with adviesNietGevolgd := some true } : Beleidsvoorstel).vastgesteld true = true ∧
    ({ b with raad := { eigenRaad := true } } : Beleidsvoorstel).vastgesteld true = false ∧
    ({ b with kenmerken := { variabel := true } } : Beleidsvoorstel).vastgesteld true = false ∧
    ({ b with kenmerken := { aandelen := true } } : Beleidsvoorstel).vastgesteld true = false ∧
    ({ b with kenmerken := { herzien := true } } : Beleidsvoorstel).vastgesteld true = false ∧
    ({ b with onderwerpen := vast.tail } : Beleidsvoorstel).vastgesteld true = false ∧
    ({ b with duidelijkEnBegrijpelijk := false } : Beleidsvoorstel).vastgesteld true = false ∧
    beursregels .gereglementeerdeMarkt none = true ∧ beursregels .gereglementeerdeMarkt (some {}) = false ∧ beursregels .multilateraleHandelsfaciliteit none = false ∧ beursregels .gereglementeerdeMarkt (some { inStatuten := false }) = true := by decide

/-- **Eisen de statuten negentig procent, dan is drie vierde te weinig**, bij een beursfonds en bij een gewone nv. -/
theorem art2_135a_zwaarder : let b : Beleidsvoorstel := { raad := { eigenRaad := false }, onderwerpenArt383 := true, onderwerpen := ({} : Beleidskenmerken).onderwerpen, stemming := { voor := 89, uitgebracht := 100 }, statutaireMeerderheid := some (9, 10) }
    b.vastgesteld true = false ∧ b.vastgesteld false = false ∧
    ({ b with stemming := { b.stemming with voor := 90 } } : Beleidsvoorstel).vastgesteld true = true ∧
    ({ b with stemming := { b.stemming with voor := 90 } } : Beleidsvoorstel).vastgesteld false = true ∧
    ({ b with statutaireMeerderheid := none } : Beleidsvoorstel).vastgesteld true = true := by decide

/-- **Vergat een gewone nv haar ondernemingsraad te vragen, dan geldt het loonbeleid toch; bij een beursfonds niet.** Een
standpunt achterhouden dat er wel is, helpt nergens. -/
theorem art2_135_zonderStandpunt : let o := ({} : Beleidskenmerken).onderwerpen
    let b (r : Raadsstandpunt) : Beleidsvoorstel :=
      { raad := r, onderwerpenArt383 := true, onderwerpen := o, stemming := { voor := 80, uitgebracht := 100 } }
    (b { eigenRaad := true }).vastgesteld false = true ∧ (b { eigenRaad := true }).vastgesteld true = false ∧
    (b { eigenRaad := true, gelegenheidVoorOproeping := true, standpuntMeegestuurd := some false }).vastgesteld false = false ∧
    (b { eigenRaad := true, gelegenheidVoorOproeping := true, standpuntMeegestuurd := some false }).vastgesteld true = false ∧
    (b { eigenRaad := true, gelegenheidVoorOproeping := true }).vastgesteld true = true := by decide

/-- **Een beleid met bonussen en aandelen zegt ook hoe zij worden gemeten, teruggehaald en vastgehouden.** Zonder het
maatschappelijk draagvlak is ook een eenvoudig beleid onvolledig. Een houdperiode die er niet is, hoeft er niet in. -/
theorem art2_135a_onderdelen : let vol : List Beleidsonderwerp := ({ variabel := true, betaaltermijn := true, aandelen := true, houdperiode := true, herzien := true } : Beleidskenmerken).onderwerpen
    let b (o : List Beleidsonderwerp) (k : Beleidskenmerken) : Bool := Beleidsvoorstel.vastgesteld { raad := { eigenRaad := false }, onderwerpen := o, kenmerken := k, stemming := { voor := 80, uitgebracht := 100 } } true
    vol.length = 17 ∧ b vol { variabel := true, aandelen := true, herzien := true } = true ∧
    [Beleidsonderwerp.identiteitMissieWaarden, .verhoudingen, .draagvlak].all (fun o => !b (vol.erase o) {}) = true ∧
    [Beleidsonderwerp.doelen, .meetmethoden, .mogelijkeTerugvordering].all (fun o => !b (vol.erase o) { variabel := true } && b (vol.erase o) {}) = true ∧
    [Beleidsonderwerp.looptijdRechten, .bijdrageAandelen].all (fun o => !b (vol.erase o) { aandelen := true } && b (vol.erase o) {}) = true ∧
    b (vol.erase .betaaltermijn) { variabel := true } = true ∧
    b (vol.erase .betaaltermijn) { variabel := true, betaaltermijn := true } = false ∧
    b (vol.erase .houdperiode) { aandelen := true } = true ∧
    b (vol.erase .houdperiode) { aandelen := true, houdperiode := true } = false ∧
    b (vol.erase .wijzigingen) { herzien := true } = false ∧
    b (vol.erase .reactieOpStemmingen) { herzien := true } = false := by decide +kernel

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

/-- Art. 2:135 lid 9 en 2:135a lid 1 en 4: waarop de beloning steunt. `laatsteVoorstelVastgesteld`: de algemene
vergadering stelde het laatst voorgelegde beleid vast; anders geldt het bestaande beleid of de bestaande praktijk. Afwijken
van het geldende beleid kan alleen bij een beursvennootschap (lid 1), in uitzonderlijke omstandigheden, op de onderdelen en
met de procedure die het beleid zelf noemt, en "uiterlijk totdat een nieuw bezoldigingsbeleid is vastgesteld":
`nieuwBeleidSindsAfwijking`. -/
@[artikel "2:135" 9, artikel "2:135a" 1, artikel "2:135a" 4]
def beloningsgrondslag (n : Notering) (fonds : Option Beleggingsfonds)
    (laatsteVoorstelVastgesteld uitzonderlijk volgensProcedureEnOnderdelenVanBeleid nieuwBeleidSindsAfwijking : Bool) :
    Beloningsgrondslag :=
  if beursregels n fonds && uitzonderlijk && volgensProcedureEnOnderdelenVanBeleid && !nieuwBeleidSindsAfwijking then .tijdelijkeAfwijking
  else if laatsteVoorstelVastgesteld then .vastgesteldBeleid else .bestaandBeleidOfPraktijk

/-- Art. 2:135 lid 9, slot: is het beleid niet vastgesteld, dan legt de nv "aan de volgende algemene vergadering een
herzien beleid voor ter vaststelling". `herzienVoorgelegd`: de vergadering waaraan zij dat deed. -/
@[artikel "2:135" 9]
def art2_135_lid9_herzienVoorgelegd (beleidVastgesteld : Bool) (volgendeVergadering : Dag) (herzienVoorgelegd : Option Dag) : Bool :=
  beleidVastgesteld || herzienVoorgelegd == some volgendeVergadering

/-- Art. 2:135a lid 2: het beleid moet op deze dag opnieuw aan de vergadering zijn voorgelegd: ten minste elke vier jaar. -/
@[artikel "2:135a" 2]
def art2_135a_opnieuwVoorleggen (vastgesteld op : Dag) : Bool := decide (Kalender.jarenLater vastgesteld 4 < op)

/-- Art. 2:135b lid 6, derde zin: het verslag op de website mag nog persoonsgegevens van bestuurders bevatten: tien
jaar, en daarna niet meer. -/
@[artikel "2:135b" 6]
def art2_135b_metPersoonsgegevens (gepubliceerd op : Dag) : Bool := decide (gepubliceerd ≤ op ∧ op ≤ Kalender.jarenLater gepubliceerd 10)

/-- Art. 2:135b lid 6, eerste en tweede zin: het verslag is na de algemene vergadering op de website gezet en daar
"toegankelijk gedurende tien jaar". `verwijderd`: de eerste dag waarop het er niet meer staat. -/
@[artikel "2:135b" 6]
def art2_135b_lid6_gepubliceerd (vergadering : Dag) (opWebsite verwijderd : Option Dag) : Bool :=
  opWebsite.any fun d => decide (vergadering ≤ d) && verwijderd.all (Kalender.jarenLater d 10 < ·)

/-- Art. 2:135a lid 7: het beleid is goed gepubliceerd. -/
@[artikel "2:135a" 7]
def art2_135a_lid7_gepubliceerd (onverwijldOpWebsite metDatumEnUitslag nogToegankelijkZolangHetGeldt : Bool) : Bool := onverwijldOpWebsite && metDatumEnUitslag && nogToegankelijkZolangHetGeldt

/-- **Een talent willen houden is op zich niet uitzonderlijk genoeg om van het beleid af te wijken**, een dreigend
faillissement wel, maar alleen bij een beursfonds en tot er nieuw beleid is. Zegt de vergadering nee, dan gaat de
betaling door zoals zij was, en ligt er de volgende keer een herzien voorstel. -/
theorem art2_135a_afwijken : let nood := art2_135a_uitzonderlijk false true; let markt := Notering.gereglementeerdeMarkt
    beloningsgrondslag markt none true nood true false = .tijdelijkeAfwijking ∧
    beloningsgrondslag markt none true nood true true = .vastgesteldBeleid ∧
    beloningsgrondslag markt none false nood true false = .tijdelijkeAfwijking ∧
    beloningsgrondslag .geen none true nood true false = .vastgesteldBeleid ∧
    beloningsgrondslag markt (some {}) true nood true false = .vastgesteldBeleid ∧
    beloningsgrondslag markt none false (art2_135a_uitzonderlijk false false) true false = .bestaandBeleidOfPraktijk ∧
    beloningsgrondslag markt none true (art2_135a_uitzonderlijk true false) false false = .vastgesteldBeleid ∧
    art2_135_lid9_herzienVoorgelegd false 100 none = false ∧
    art2_135_lid9_herzienVoorgelegd false 100 (some 100) = true ∧
    art2_135_lid9_herzienVoorgelegd false 100 (some 200) = false ∧
    art2_135_lid9_herzienVoorgelegd true 100 none = true ∧
    art2_135a_opnieuwVoorleggen (Datum.nr ⟨2022, 5, 1⟩) (Datum.nr ⟨2026, 5, 1⟩) = false ∧
    art2_135a_opnieuwVoorleggen (Datum.nr ⟨2022, 5, 1⟩) (Datum.nr ⟨2026, 5, 2⟩) = true ∧
    art2_135a_uitzonderlijk true false = true ∧ art2_135a_lid7_gepubliceerd true false true = false ∧
    art2_135a_lid7_gepubliceerd true true true = true ∧
    art2_135a_lid7_gepubliceerd false true true = false ∧
    art2_135a_lid7_gepubliceerd true true false = false := by decide +kernel

/-- **Het loonverslag blijft tien jaar op de website staan, en daarna gaan de namen eraf.** Eerder weghalen mag niet. -/
theorem art2_135b_tienJaar : let d := Datum.nr ⟨2016, 5, 1⟩; let e := Datum.nr ⟨2026, 5, 1⟩
    art2_135b_metPersoonsgegevens d e = true ∧ art2_135b_metPersoonsgegevens d (e + 1) = false ∧
    art2_135b_metPersoonsgegevens d (d - 1) = false ∧
    art2_135b_lid6_gepubliceerd d (some d) none = true ∧ art2_135b_lid6_gepubliceerd d (some d) (some e) = false ∧
    art2_135b_lid6_gepubliceerd d (some d) (some (e + 1)) = true ∧ art2_135b_lid6_gepubliceerd d none none = false ∧
    art2_135b_lid6_gepubliceerd d (some (d - 1)) none = false := by decide +kernel

/-! ## De beloning zelf en bonussen (art. 2:135 lid 4–8) -/

/-- Een voorstel aan de algemene vergadering voor "regelingen in de vorm van aandelen of rechten tot het nemen van
aandelen". -/
@[artikel "2:135" 5]
structure Aandelenvoorstel where
  /-- Het bepaalt "hoeveel aandelen of rechten … aan het bestuur mogen worden toegekend". -/
  aantalBepaald : Bool := true
  /-- Het bepaalt "welke criteria gelden voor toekenning of wijziging". -/
  criteriaBepaald : Bool := true
  goedgekeurd : Bool := false
  deriving DecidableEq, Repr

/-- De vaststelling van de beloning van een bestuurder. -/
@[artikel "2:135" 4, artikel "2:135" 5]
structure Beloningsbesluit where
  door : Vennootschapsorgaan
  /-- Het orgaan dat de statuten aanwijzen. -/
  aangewezen : Option Vennootschapsorgaan := none
  /-- De beloning past binnen het beleid. -/
  binnenBeleid : Bool := true
  /-- Waarop zij steunt; een geoorloofde tijdelijke afwijking hoeft niet binnen het beleid te passen. -/
  grondslag : Beloningsgrondslag := .vastgesteldBeleid
  /-- Lid 5: de beloning is een regeling in aandelen of rechten daarop, met dit voorstel. -/
  aandelenregeling : Option Aandelenvoorstel := none
  deriving DecidableEq, Repr

/-- Art. 2:135 lid 4: wie de beloning vaststelt: de algemene vergadering, "tenzij bij de statuten een ander orgaan is
aangewezen"; dan alleen dat orgaan. Wie geen orgaan van de nv is, kan niet worden aangewezen. -/
@[artikel "2:135" 4]
def bezoldigingsorgaan (aangewezen : Option Vennootschapsorgaan) : Vennootschapsorgaan :=
  (aangewezen.filter (·.orgaan)).getD .algemeneVergadering

/-- Art. 2:135 lid 5: is een ander orgaan aangewezen, dan heeft een aandelenregeling goedkeuring van de algemene
vergadering nodig, op een voorstel met aantal en criteria. Uitkomst: (intern in orde, de nv is gebonden): het ontbreken
van de goedkeuring "tast de vertegenwoordigingbevoegdheid van het orgaan niet aan". -/
@[artikel "2:135" 5]
def Beloningsbesluit.goedkeuring (b : Beloningsbesluit) (orgaanVertegenwoordigt : Bool) : Bool × Bool :=
  zonderGoedkeuring (b.door != .algemeneVergadering && b.aandelenregeling.isSome)
    (b.aandelenregeling.any fun v => v.aantalBepaald && v.criteriaBepaald && v.goedgekeurd) orgaanVertegenwoordigt

/-- Art. 2:135 lid 4 en 5 en 2:135a lid 4: het besluit is intern in orde: van het bevoegde orgaan, binnen het beleid of
met een geoorloofde afwijking, en met de goedkeuring die nodig is. -/
@[artikel "2:135" 4, artikel "2:135" 5, artikel "2:135a" 4]
def Beloningsbesluit.inOrde (b : Beloningsbesluit) : Bool :=
  (b.binnenBeleid || b.grondslag == .tijdelijkeAfwijking) && b.door == bezoldigingsorgaan b.aangewezen && (b.goedkeuring true).1

/-- Een onderdeel van de beloning. -/
@[artikel "2:135" 6]
inductive Beloningsdeel where
  | vast
  /-- Het niet vaste deel dat afhangt van doelen of omstandigheden. -/
  | bonus
  deriving DecidableEq, Repr

/-- Art. 2:135 lid 6: wat wordt uitbetaald. Het orgaan dat de beloning vaststelt, "is bevoegd" een bonus te verlagen tot
een passende hoogte als uitkeren naar redelijkheid en billijkheid onaanvaardbaar zou zijn. `aangepastDoor`: wie dat
deed; doet niemand het, dan blijft de bonus zoals hij was. -/
@[artikel "2:135" 6]
def Beloningsdeel.uitbetaling (d : Beloningsdeel) (bedrag : Nat) (onaanvaardbaar : Bool) (passend : Nat)
    (aangewezen aangepastDoor : Option Vennootschapsorgaan) : Nat :=
  if d == .bonus && onaanvaardbaar && aangepastDoor == some (bezoldigingsorgaan aangewezen) then min bedrag passend else bedrag

/-- Wie een te hoge bonus namens de nv terugvordert. -/
@[artikel "2:135" 8]
inductive Terugvorderaar where
  | vennootschap | raadVanCommissarissen
  /-- Alleen als de taken zijn verdeeld (art. 2:129a). -/
  | nietUitvoerendeBestuurders (takenVerdeeld : Bool)
  /-- "een bijzondere vertegenwoordiger die is aangewezen door de algemene vergadering". -/
  | bijzondereVertegenwoordiger (aangewezenDoor : Vennootschapsorgaan)
  | aandeelhouder
  deriving DecidableEq, Repr

/-- Art. 2:135 lid 8: hij kan de vordering instellen. -/
@[artikel "2:135" 8]
def Terugvorderaar.bevoegd : Terugvorderaar → Bool
  | .aandeelhouder => false
  | .nietUitvoerendeBestuurders t => t
  | .bijzondereVertegenwoordiger o => o == .algemeneVergadering
  | .vennootschap | .raadVanCommissarissen => true

/-- Art. 2:135 lid 8: wat van een uitbetaalde bonus terug moet: wat steunt op onjuiste informatie over de doelen of omstandigheden. De regels over onverschuldigde betaling (Boek 6) gelden mee. -/
@[artikel "2:135" 8]
def art2_135_lid8_terug (d : Beloningsdeel) (uitbetaald bijJuisteInformatie : Nat) : Nat := if d == .bonus then uitbetaald - bijJuisteInformatie else 0

-- Art. 2:135 lid 8, slot: "Afdeling 2 van titel 4 van Boek 6 is van overeenkomstige toepassing."
attribute [artikel "2:135" 8] art6_203_terugvordering art6_205_verzuimgrond

/-- **Een bestuurder die wist dat de cijfers niet klopten, is meteen in verzuim met het terugbetalen van zijn bonus**,
zonder aanmaning (art. 6:205). Wie het niet wist, krijgt eerst een aanmaning. Alleen het deel dat te veel was, is zonder
rechtsgrond betaald. -/
theorem art2_135_lid8_kwadeTrouw (d : Dag) :
    let teVeel := art2_135_lid8_terug .bonus 100 30
    let schuld (wist : Bool) : Tekortkoming := { opeisbaar := d, oorzaak := { schuld := true }, gronden := art6_205_verzuimgrond d wist }
    art6_203_terugvordering (teVeel == 0) (.geldsom teVeel) = some (.geldsom 70) ∧
    (schuld true).inVerzuim d = true ∧ (schuld false).inVerzuim d = false :=
  ⟨by decide, (art6_205_ontvangst d).1, (art6_205_ontvangst d).2⟩

/-- **Bleken de cijfers mooier dan de waarheid, dan moet de bonus terug voor zover hij te hoog was; het vaste loon blijft.** De commissarissen kunnen dat eisen als het bestuur het niet doet, een losse aandeelhouder niet. -/
theorem art2_135_bonus : art2_135_lid8_terug .bonus 100 30 = 70 ∧ art2_135_lid8_terug .vast 100 30 = 0 ∧
    art2_135_lid8_terug .bonus 30 100 = 0 ∧
    Beloningsdeel.bonus.uitbetaling 100 true 20 none (some .algemeneVergadering) = 20 ∧
    Beloningsdeel.vast.uitbetaling 100 true 20 none (some .algemeneVergadering) = 100 ∧
    Beloningsdeel.bonus.uitbetaling 100 true 20 none none = 100 ∧
    Beloningsdeel.bonus.uitbetaling 100 true 20 (some .raadVanCommissarissen) (some .algemeneVergadering) = 100 ∧
    Beloningsdeel.bonus.uitbetaling 100 true 20 (some .raadVanCommissarissen) (some .raadVanCommissarissen) = 20 ∧
    Beloningsdeel.bonus.uitbetaling 100 false 20 none (some .algemeneVergadering) = 100 ∧
    Beloningsdeel.bonus.uitbetaling 100 true 200 none (some .algemeneVergadering) = 100 ∧
    Terugvorderaar.raadVanCommissarissen.bevoegd = true ∧ Terugvorderaar.aandeelhouder.bevoegd = false ∧
    (Terugvorderaar.nietUitvoerendeBestuurders false).bevoegd = false ∧
    (Terugvorderaar.nietUitvoerendeBestuurders true).bevoegd = true ∧
    (Terugvorderaar.bijzondereVertegenwoordiger .algemeneVergadering).bevoegd = true ∧
    (Terugvorderaar.bijzondereVertegenwoordiger .bestuur).bevoegd = false ∧
    Terugvorderaar.vennootschap.bevoegd = true := by decide

/-- **Commissarissen mogen het loon bepalen als de statuten dat zeggen, en dan kan de vergadering het niet zelf meer
doen.** Aandelen weggeven kunnen zij alleen met goedkeuring van de aandeelhouders, op een voorstel met aantal en
criteria; zonder die goedkeuring is de nv toch gebonden. De ondernemingsraad kan het niet krijgen, want die is geen
orgaan van de vennootschap. -/
theorem art2_135_aandelen : let rvc : Beloningsbesluit := { door := .raadVanCommissarissen, aangewezen := some .raadVanCommissarissen }; let v : Aandelenvoorstel := { goedgekeurd := true }
    Beloningsbesluit.inOrde { door := .algemeneVergadering, aandelenregeling := some {} } = true ∧
    Beloningsbesluit.inOrde { door := .raadVanCommissarissen } = false ∧
    rvc.inOrde = true ∧ ({ rvc with door := .algemeneVergadering } : Beloningsbesluit).inOrde = false ∧
    ({ rvc with aandelenregeling := some {} } : Beloningsbesluit).inOrde = false ∧
    ({ rvc with aandelenregeling := some {} } : Beloningsbesluit).goedkeuring true = (false, true) ∧
    ({ rvc with aandelenregeling := some v } : Beloningsbesluit).inOrde = true ∧
    ({ rvc with aandelenregeling := some { v with criteriaBepaald := false } } : Beloningsbesluit).inOrde = false ∧
    ({ rvc with aandelenregeling := some { v with aantalBepaald := false } } : Beloningsbesluit).inOrde = false ∧
    Beloningsbesluit.inOrde { door := .buitenstaander, aangewezen := some .buitenstaander } = false := by decide

/-- **Buiten het beleid betalen mag alleen in echte nood, en alleen op de beurs.** -/
theorem art2_135_buitenBeleid : let nood := art2_135a_uitzonderlijk false true
    let b (n : Notering) (nieuw : Bool) : Beloningsbesluit :=
      { door := .algemeneVergadering, binnenBeleid := false, grondslag := beloningsgrondslag n none true nood true nieuw }
    (b .gereglementeerdeMarkt false).inOrde = true ∧ (b .gereglementeerdeMarkt true).inOrde = false ∧
    (b .geen false).inOrde = false ∧ ({ b .geen false with binnenBeleid := true } : Beloningsbesluit).inOrde = true := by decide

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

/-- Waarvoor de persoonsgegevens van bestuurders in het verslag worden gebruikt. -/
@[artikel "2:135b" 4]
inductive Verslagdoel where
  /-- "de transparantie … te vergroten ten behoeve van het afleggen van verantwoording aan de algemene vergadering" -/
  | verantwoordingAanVergadering
  /-- Bijvoorbeeld reclame of werving. -/
  | anders
  deriving DecidableEq, Repr

/-- Het bezoldigingsverslag. -/
@[artikel "2:135b" 1, artikel "2:135b" 2, artikel "2:135b" 3, artikel "2:135b" 4, artikel "2:135b" 5, artikel "2:135b" 7]
structure Bezoldigingsverslag where
  /-- Lid 1: het volgnummer van het boekjaar waar het over gaat. -/
  boekjaar : Nat
  /-- Lid 1: "duidelijk en begrijpelijk". -/
  duidelijk : Bool := true
  /-- Lid 1: "een overzicht van alle bezoldigingen", toegekend of verschuldigd. -/
  alleBezoldigingen : Bool := true
  /-- Lid 3: de onderwerpen per bestuurder; elke bestuurder heeft een nummer. -/
  perBestuurder : List (Nat × List Verslagonderwerp)
  /-- Lid 2: hoe met de vorige stemming rekening is gehouden. -/
  reactieOpVorigeStemming : Bool := true
  /-- Lid 4: waarvoor de persoonsgegevens worden verwerkt. -/
  doelen : List Verslagdoel := [.verantwoordingAanVergadering]
  /-- Lid 5: het noemt gegevens over de gezinssituatie. -/
  noemtGezinssituatie : Bool := false
  /-- Lid 7: een accountant van art. 2:393 controleerde of alles erin staat. -/
  gecontroleerdDoor : Option Controleur := some .registeraccountant
  deriving DecidableEq, Repr

/-- Art. 2:135b lid 3: over deze bestuurder staat alles erin wat bij hem aan de orde is. -/
@[artikel "2:135b" 3]
def Bezoldigingsverslag.compleetOver (v : Bezoldigingsverslag) (bestuurder : Nat) (doetZichVoor : Verslagonderwerp → Bool) : Bool :=
  v.perBestuurder.any fun (wie, onderwerpen) => wie == bestuurder &&
    [Verslagonderwerp.totaalPerOnderdeel, .aandeelVastEnVariabel, .strooktMetBeleid, .toepassingDoelen, .ontwikkelingVijfJaar, .vanDochters,
      .aandelenEnOpties, .terugvordering, .afwijkingBesluitvorming, .afwijkingBeleid, .gegevensArt383].all fun o =>
        !o.verplicht doetZichVoor || onderwerpen.contains o

/-- Art. 2:135b lid 1–5 en 7: het verslag over dit boekjaar voldoet. `bestuurders`: wie in dat jaar een beloning kreeg,
met wat zich bij hem voordeed. `eerdereStemming`: er is al eens over een verslag gestemd; anders valt er niets toe te
lichten. -/
@[artikel "2:135b" 1, artikel "2:135b" 2, artikel "2:135b" 3, artikel "2:135b" 4, artikel "2:135b" 5, artikel "2:135b" 7]
def Bezoldigingsverslag.voldoet (v : Bezoldigingsverslag) (boekjaar : Nat) (bestuurders : List (Nat × (Verslagonderwerp → Bool)))
    (eerdereStemming : Bool) : Bool :=
  v.boekjaar == boekjaar && v.duidelijk && v.alleBezoldigingen && bestuurders.all (fun (wie, voor) => v.compleetOver wie voor) &&
    (!eerdereStemming || v.reactieOpVorigeStemming) && v.doelen.all (· == .verantwoordingAanVergadering) && !v.noemtGezinssituatie &&
    v.gecontroleerdDoor.any (·.bevoegd)

/-- Art. 2:135b lid 2: de stem over het verslag bindt de nv: zij is adviserend. Alleen de stem over het beleid telt echt. -/
@[artikel "2:135b" 2]
def art2_135b_stemBindt (overVerslag : Bool) : Bool := !overVerslag

/-- **Aandeelhouders mogen het loonverslag afkeuren, maar er verandert niets door**, behalve dat de nv volgend jaar moet
uitleggen wat zij ermee deed. Over de kinderen van de topman hoort er niets in, en over elke bestuurder moet alles erin
staan. -/
theorem art2_135b_verslag : let zeven : List Verslagonderwerp := [.totaalPerOnderdeel, .aandeelVastEnVariabel, .strooktMetBeleid, .toepassingDoelen, .ontwikkelingVijfJaar, .aandelenEnOpties, .gegevensArt383]
    let v : Bezoldigingsverslag := { boekjaar := 5, perBestuurder := [(1, zeven), (2, zeven)] }; let niets : Verslagonderwerp → Bool := fun _ => false
    let ok (v : Bezoldigingsverslag) (voor : Verslagonderwerp → Bool) : Bool := v.voldoet 5 [(1, niets), (2, voor)] true
    ok v niets = true ∧ ok v (· == .terugvordering) = false ∧ ok v (· == .vanDochters) = false ∧
    ok v (· == .afwijkingBeleid) = false ∧ ok v (· == .afwijkingBesluitvorming) = false ∧
    ok { v with perBestuurder := [(1, zeven)] } niets = false ∧
    ok { v with perBestuurder := [(1, zeven), (2, zeven.erase .ontwikkelingVijfJaar)] } niets = false ∧
    ok { v with perBestuurder := [(1, zeven), (2, .terugvordering :: zeven)] } (· == .terugvordering) = true ∧
    ok { v with duidelijk := false } niets = false ∧ ok { v with alleBezoldigingen := false } niets = false ∧
    v.voldoet 6 [(1, niets)] true = false ∧
    ok { v with noemtGezinssituatie := true } niets = false ∧
    ok { v with doelen := [.verantwoordingAanVergadering, .anders] } niets = false ∧
    ok { v with reactieOpVorigeStemming := false } niets = false ∧
    ({ v with reactieOpVorigeStemming := false } : Bezoldigingsverslag).voldoet 5 [(1, niets)] false = true ∧
    ok { v with gecontroleerdDoor := some .ander } niets = false ∧
    ok { v with gecontroleerdDoor := none } niets = false ∧
    art2_135b_stemBindt true = false ∧ art2_135b_stemBindt false = true := by decide

/-- Art. 2:145: wie de commissarissen beloont, en of de regels voor beleid en verslag van een beursvennootschap ook voor
hen gelden (`beursregels`, met de leeskeuze voor beleggingsmaatschappijen). -/
@[artikel "2:145" 1, artikel "2:145" 2]
def art2_145_commissarissen (door : Vennootschapsorgaan) (n : Notering) (fonds : Option Beleggingsfonds) : Bool × Bool := (door == .algemeneVergadering, beursregels n fonds)

/-- **Commissarissen kunnen nooit hun eigen loon bepalen**: dat doet alleen de algemene vergadering, ook als de statuten het loon van het bestuur aan hen overlaten. -/
theorem art2_145_eigenLoon : art2_145_commissarissen .raadVanCommissarissen .geen none = (false, false) ∧
    art2_145_commissarissen .algemeneVergadering .gereglementeerdeMarkt none = (true, true) ∧
    art2_145_commissarissen .algemeneVergadering .gereglementeerdeMarkt (some {}) = (true, false) ∧
    Beloningsbesluit.inOrde { door := .raadVanCommissarissen, aangewezen := some .raadVanCommissarissen } = true := by decide

/-- Op de dag van publicatie staat de naam er al bij. -/
theorem art2_135b_eersteDag (d : Dag) (h : d ≤ Kalender.jarenLater d 10) : art2_135b_metPersoonsgegevens d d = true := by simp [art2_135b_metPersoonsgegevens, h]

end Wetgeving.BurgerlijkWetboek
