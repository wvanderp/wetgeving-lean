import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.CollectieveActie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.ElektronischVerkeer
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnrechtmatigeDaad
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Overeenkomst

/-!
# Burgerlijk Wetboek Boek 6: oneerlijke handelspraktijken (art. 6:193a–6:193j)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

De begrippen consument, handelaar en handelspraktijk staan in `Overeenkomst.lean`. `Oneerlijkheidsgrond` zegt waarom een praktijk oneerlijk is en `Handelspraktijk.onrechtmatig` of de handelaar daarmee onrechtmatig handelt. "Een besluit dat hij anders niet
had genomen" gaat steeds over de gemiddelde consument (lid 2 van art. 6:193a) en is invoer: `anderBesluit`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Milieuclaims en keurmerken (art. 6:193a) -/

/-- Een boodschap over het milieu (art. 6:193a lid 1 onder q en r). -/
@[artikel "6:193a" 1]
structure Milieuboodschap where
  /-- Gedaan in een commerciële communicatie, in welke vorm ook, dus ook met een logo of merknaam. -/
  commercieel : Bool
  /-- Het recht verplicht haar. -/
  wettelijkVerplicht : Bool := false
  /-- Zij stelt of impliceert een positief, geen, minder schadelijk of verbeterd effect op het milieu. -/
  gunstigEffect : Bool
  /-- Zij is in een duurzaamheidskeurmerk opgenomen. -/
  inKeurmerk : Bool := false
  /-- Zij is op hetzelfde medium duidelijk en in het oog springend gespecificeerd. -/
  gespecificeerd : Bool := false
  deriving DecidableEq, Repr

/-- Onder q: een milieuclaim. -/
@[artikel "6:193a" 1]
def Milieuboodschap.claim (m : Milieuboodschap) : Bool := m.commercieel && !m.wettelijkVerplicht && m.gunstigEffect

/-- Onder r: een generieke milieuclaim, zoals "milieuvriendelijk" zonder uitleg. -/
@[artikel "6:193a" 1]
def Milieuboodschap.generiek (m : Milieuboodschap) : Bool := m.claim && !m.inKeurmerk && !m.gespecificeerd

/-- Een regeling achter een keurmerk (art. 6:193a lid 1 onder t). -/
@[artikel "6:193a" 1]
structure Certificeringsregeling where
  verificatieDoorDerde : Bool
  voorwaardenOpenbaar : Bool
  /-- 1°: open voor alle handelaren die kunnen en willen voldoen, op transparante, eerlijke en niet-discriminerende voorwaarden. -/
  openVoorAllen : Bool
  /-- 2°: de eisen zijn uitgewerkt in overleg met deskundigen en belanghebbenden. -/
  inOverleg : Bool
  /-- 3°: er zijn procedures bij niet-naleving, met intrekking of schorsing. -/
  sancties : Bool
  /-- 4°: het toezicht volgt een objectieve procedure door een bekwame en onafhankelijke derde. -/
  onafhankelijkToezicht : Bool
  deriving DecidableEq, Repr

@[artikel "6:193a" 1]
def Certificeringsregeling.voldoet (c : Certificeringsregeling) : Bool := c.verificatieDoorDerde && c.voorwaardenOpenbaar && c.openVoorAllen && c.inOverleg && c.sancties && c.onafhankelijkToezicht

/-! ## Misleiding (art. 6:193c en 6:193d) -/

/-- Wat de informatie doet (art. 6:193c lid 1). Waarover zij gaat, staat in de lijst a–g, maar die geeft alleen voorbeelden ("zoals"). -/
@[artikel "6:193c" 1]
structure Verkoopinformatie where
  feitelijkOnjuist : Bool
  /-- Zij misleidt de gemiddelde consument of kan dat, al dan niet door de algemene presentatie. -/
  misleidt : Bool
  anderBesluit : Bool
  deriving DecidableEq, Repr

@[artikel "6:193c" 1]
def Verkoopinformatie.misleidend (i : Verkoopinformatie) : Bool := (i.feitelijkOnjuist || i.misleidt) && i.anderBesluit

/-- De bijzondere gevallen van art. 6:193c lid 2. -/
@[artikel "6:193c" 2]
inductive BijzondereMisleiding where
  /-- a: verwarring met producten, merken, namen of kenmerken van een concurrent, ook door vergelijkende reclame. -/
  | verwarring
  /-- b: een verplichting uit een gedragscode niet nakomen. -/
  | gedragscode (concreetEnKenbaar zegtGebondenTeZijn anderBesluit : Bool)
  /-- c: een goed als identiek voorstellen aan dat in een andere lidstaat, terwijl het aanzienlijk verschilt. -/
  | andereSamenstelling (aanzienlijkVerschil gerechtvaardigd : Bool)
  /-- d: een milieuclaim over toekomstige prestaties. `verplichtingen`: duidelijk, objectief, openbaar en verifieerbaar; `uitvoeringsplan`: uitvoerig en realistisch, met meetbare en tijdsgebonden doelen; `externGeverifieerd`: regelmatig, door een onafhankelijke
  deskundige, met openbare bevindingen. -/
  | toekomstigeMilieuclaim (verplichtingen uitvoeringsplan externGeverifieerd : Bool)
  /-- e: reclame met voordelen die irrelevant zijn en niet uit het product of de activiteit voortvloeien. -/
  | irrelevantVoordeel (irrelevant uitKenmerk : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:193c lid 2. De eis dat de consument anders had besloten, staat in de tekst alleen bij onder b. -/
@[artikel "6:193c" 2]
def BijzondereMisleiding.misleidend : BijzondereMisleiding → Bool
  | .verwarring => true
  | .gedragscode c g b => c && g && b
  | .andereSamenstelling v g => v && !g
  | .toekomstigeMilieuclaim v u e => !(v && u && e)
  | .irrelevantVoordeel i k => i && !k

/-- **"Klimaatneutraal in 2040" mag alleen met een plan dat een buitenstaander controleert.** Dat het plan bestaat, is niet genoeg. -/
theorem art6_193c_klimaatneutraal : (BijzondereMisleiding.toekomstigeMilieuclaim true true false).misleidend = true ∧ (BijzondereMisleiding.toekomstigeMilieuclaim true true true).misleidend = false ∧
    (BijzondereMisleiding.gedragscode true false true).misleidend = false := by decide

/-- Wat er met essentiële informatie gebeurde (art. 6:193d lid 2 en 3). -/
@[artikel "6:193d" 2, artikel "6:193d" 3]
inductive Informatielot where
  | weggelaten
  | verborgen
  /-- Onduidelijk, onbegrijpelijk of dubbelzinnig. -/
  | onduidelijk
  | teLaat
  /-- Het commerciële oogmerk blijkt niet, terwijl het ook niet duidelijk is uit de context. -/
  | oogmerkVerzwegen
  /-- Duidelijk en op tijd gegeven. -/
  | gegeven
  /-- Lid 4: het medium was beperkt, en de informatie is langs een andere weg beschikbaar gesteld (oordeel). -/
  | langsAndereWeg
  deriving DecidableEq, Repr

/-- Art. 6:193d: is dit een misleidende omissie? Lid 4 geldt voor weglaten en verbergen. -/
@[artikel "6:193d" 1, artikel "6:193d" 2, artikel "6:193d" 3, artikel "6:193d" 4]
def Informatielot.misleidendeOmissie (l : Informatielot) (essentieel anderBesluit : Bool) : Bool := anderBesluit && match l with
  | .weggelaten | .verborgen | .onduidelijk | .teLaat => essentieel
  | .oogmerkVerzwegen => true
  | .gegeven | .langsAndereWeg => false

/-! ## Wat essentieel is (art. 6:193e en 6:193f) -/

/-- Informatie bij een uitnodiging tot aankoop (art. 6:193e lid 1). -/
@[artikel "6:193e" 1]
inductive Aankoopinformatie where
  /-- a -/ | kenmerken
  /-- b -/ | identiteitEnAdres
  /-- c: de prijs met belastingen, of hoe die wordt berekend, en de extra kosten. -/
  | prijs
  /-- d: betaling, levering en uitvoering, als die afwijken van professionele toewijding. -/
  | afwijkendeUitvoering (wijktAf : Bool)
  /-- e -/ | herroepingsrecht (bestaat : Bool)
  /-- f: op een onlinemarktplaats: of de aanbieder een handelaar is. -/
  | aanbiederIsHandelaar (opOnlinemarktplaats : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:193e lid 1: is de informatie essentieel? Niet als zij al uit de context blijkt. -/
@[artikel "6:193e" 1]
def Aankoopinformatie.essentieel (a : Aankoopinformatie) (uitnodigingTotAankoop blijktUitContext : Bool) : Bool := uitnodigingTotAankoop && !blijktUitContext && match a with
  | .kenmerken | .identiteitEnAdres | .prijs => true
  | .afwijkendeUitvoering b | .herroepingsrecht b | .aanbiederIsHandelaar b => b

/-- Andere informatie die de wet essentieel noemt (art. 6:193e lid 2–4 en 6:193f). -/
@[artikel "6:193e" 2, artikel "6:193e" 3, artikel "6:193e" 4, artikel "6:193f"]
inductive BijzondereInformatie where
  /-- 6:193e lid 2: de belangrijkste parameters van de rangschikking van zoekresultaten. `zoekmachine`: de aanbieder is een online zoekmachine volgens Verordening (EU) 2019/1150; dan geldt het lid niet. -/
  | rangschikking (zoektOpAanbiedingen zoekmachine : Bool)
  /-- Lid 3: of en hoe is nagegaan dat beoordelingen van echte gebruikers komen. -/
  | echtheidBeoordelingen (toontBeoordelingen : Bool)
  /-- Lid 4: hoe een vergelijkingsdienst producten op milieu- of sociale kenmerken vergelijkt. -/
  | vergelijkingsmethode (vergelijktDuurzaamheid : Bool)
  /-- 6:193f, bij commerciële communicatie. a: art. 3:15d lid 1 en 2 en 3:15e lid 1. -/
  | elektronischeDienst (commercieel : Bool)
  /-- b: art. 6:230m lid 1 onder a, b, c, e–h, o en p, en 6:230v lid 1–3, 5, 6 (eerste zin) en 7. -/
  | overeenkomstOpAfstand (commercieel : Bool)
  /-- c–g: pakketreizen (7:502), geneesmiddelen, financiële producten, prijzen en het prospectus. -/
  | bijzondereWet (commercieel : Bool)
  deriving DecidableEq, Repr

@[artikel "6:193e" 2, artikel "6:193e" 3, artikel "6:193e" 4, artikel "6:193f"]
def BijzondereInformatie.essentieel : BijzondereInformatie → Bool
  | .rangschikking z m => z && !m
  | .echtheidBeoordelingen b | .vergelijkingsmethode b | .elektronischeDienst b | .overeenkomstOpAfstand b | .bijzondereWet b => b

vereist WetOpHetFinancieelToezicht art "4:20" voor BijzondereInformatie omdat "art. 6:193f onder e: informatie over financiële producten"
vereist WetOpHetFinancieelToezicht art "4:25b" voor BijzondereInformatie omdat "art. 6:193f onder e: informatie over beleggingsproducten"
vereist VerordeningOnlineTussenhandel art "2" voor BijzondereInformatie omdat "art. 6:193e lid 2: wat een online zoekmachine is"

/-- **Een prijs zonder btw in een advertentie met bestelknop is een misleidende omissie; in een naamsreclame zonder prijs of product niet.** -/
theorem art6_193e_prijs : Informatielot.weggelaten.misleidendeOmissie (Aankoopinformatie.prijs.essentieel true false) true = true ∧ Informatielot.weggelaten.misleidendeOmissie (Aankoopinformatie.prijs.essentieel false false) true = false ∧
    Informatielot.gegeven.misleidendeOmissie (Aankoopinformatie.prijs.essentieel true false) true = false ∧ Informatielot.langsAndereWeg.misleidendeOmissie (Aankoopinformatie.prijs.essentieel true false) true = false := by decide

/-- **Een webwinkel legt uit hoe hij zoekresultaten ordent, een zoekmachine hoeft dat volgens dit artikel niet**; daarvoor geldt de Europese verordening. Laat een webwinkel zijn adres weg, dan voldoet hij ook niet aan art. 3:15d, wat hij verder ook toont. -/
theorem art6_193e_en_f (a : Dienstaanbod) (hd : a.dienst.informatiemaatschappij = true) (hg : .adresVanVestiging ∉ a.getoond) : (BijzondereInformatie.rangschikking true false).essentieel = true ∧ (BijzondereInformatie.rangschikking true true).essentieel = false ∧
    (art3_15d_voldaan a = false ∧ Informatielot.weggelaten.misleidendeOmissie (BijzondereInformatie.elektronischeDienst true).essentieel true = true) := ⟨rfl, rfl, art3_15d_adresVerplicht a hd hg, rfl⟩

/-! ## De zwarte lijst (art. 6:193g) -/

/-- Praktijken die onder alle omstandigheden misleidend zijn. Heeft het onderdeel een voorwaarde of uitzondering, dan staat die als feit bij de constructor. -/
@[artikel "6:193g"]
inductive ZwarteLijst where
  /-- a: beweren aan een gedragscode gebonden te zijn. -/
  | a_gedragscode (isWaar : Bool)
  /-- b: een label aanbrengen. -/
  | b_label (toestemming : Bool)
  /-- c: beweren dat een instantie een gedragscode heeft erkend. -/
  | c_codeErkend (isWaar : Bool)
  /-- d: beweren dat een instelling de handelaar of het product aanbeveelt, erkent of goedkeurt. -/
  | d_aanbevolen (isWaar voorwaardenVervuld : Bool)
  /-- e: lokken met een prijs terwijl er een gegrond vermoeden is dat niet genoeg voor die prijs kan worden geleverd. -/
  | e_lokvoorraad (vermoedenVanTekort gemeld : Bool)
  /-- f: lokken met een prijs, dan weigeren te tonen of te leveren of een gebrekkig exemplaar tonen, om een ander product aan te prijzen. -/
  | f_lokken (weigertOfToontGebrekkig omAnderAanTePrijzen : Bool)
  /-- g: bedrieglijk beweren dat het aanbod maar heel kort geldt. -/
  | g_valseHaast (isWaar : Bool)
  /-- h: klantendienst beloven en die in een andere taal geven. -/
  | h_andereTaal (voorafGemeld : Bool)
  /-- i: doen alsof verkoop legaal is. -/
  | i_legaal (isWaar : Bool)
  /-- j: wettelijke rechten als eigen voordeel voorstellen. -/
  | j_wettelijkRecht
  /-- k: betaalde redactionele inhoud. -/
  | k_advertorial (duidelijkHerkenbaar : Bool)
  /-- l: onjuiste beweringen over gevaar voor de veiligheid. -/
  | l_gevaar (isWaar : Bool)
  /-- m: doelbewust doen denken dat een bepaalde fabrikant het maakte. -/
  | m_nabootsing (doelbewust isWaar : Bool)
  /-- n: een piramidesysteem: de vergoeding komt eerder uit nieuwe deelnemers dan uit verkoop. -/
  | n_piramide (tegenBetaling vooralUitAanbrengen : Bool)
  /-- o: beweren te stoppen of te verhuizen. -/
  | o_opheffing (isWaar : Bool)
  /-- p: beweren dat een product helpt bij kansspelen. -/
  | p_kansspel
  /-- q: bedrieglijk beweren dat een product geneest. -/
  | q_genezing (isWaar : Bool)
  /-- r: onjuiste marktinformatie om ongunstiger voorwaarden te laten aanvaarden. -/
  | r_markt (isWaar metDieBedoeling : Bool)
  /-- s: een wedstrijd zonder de prijs of een redelijk alternatief toe te kennen. -/
  | s_prijsvraag (prijsOfAlternatiefToegekend : Bool)
  /-- t: "gratis", terwijl er meer te betalen is dan onvermijdelijke kosten van reactie, afhalen of bezorgen. -/
  | t_gratis (alleenOnvermijdelijkeKosten : Bool)
  /-- u: reclame met een factuur, alsof er al is besteld. -/
  | u_factuur (alBesteld : Bool)
  /-- v: zich bedrieglijk als consument voordoen. -/
  | v_alsConsument
  /-- w: bedrieglijk doen denken dat er service is in een andere lidstaat. -/
  | w_service (isWaar : Bool)
  /-- x: betaalde zoekresultaten. -/
  | x_betaaldeRangschikking (betaald duidelijkGemeld : Bool)
  /-- y: doorverkoop van tickets die met een bot zijn gekocht. -/
  | y_tickets (limietenElektronischOmzeild : Bool)
  /-- z: beweren dat beoordelingen van echte gebruikers komen. -/
  | z_beoordelingen (redelijkeStappenGenomen : Bool)
  /-- aa: valse beoordelingen of aanbevelingen plaatsen, of misleidend voorstellen. -/
  | aa_valseBeoordelingen
  /-- ab: een duurzaamheidskeurmerk tonen. -/
  | ab_keurmerk (regeling : Option Certificeringsregeling) (doorOverheid : Bool)
  /-- ac: een generieke milieuclaim. -/
  | ac_milieuclaim (m : Milieuboodschap) (erkendVoortreffelijk : Bool)
  /-- ad: een claim over het hele product of bedrijf, terwijl zij een deel betreft. -/
  | ad_geheel (m : Milieuboodschap) (betreftAlleenDeel : Bool)
  /-- ae: een neutraal, verminderd of positief effect claimen door compensatie van broeikasgassen. -/
  | ae_compensatie
  /-- af: wettelijke eisen aan alle producten in de categorie als eigen kenmerk voorstellen. -/
  | af_wettelijkeEis
  /-- ag: verzwijgen dat een update slecht is voor de werking. -/
  | ag_slechteUpdate
  /-- ah: een update noodzakelijk noemen die alleen functionaliteit verbetert. -/
  | ah_onnodigeUpdate (alleenFunctionaliteit : Bool)
  /-- ai: reclame voor een zaak met een ingebouwde beperking van de duurzaamheid. -/
  | ai_ingebouwdeSlijtage (handelaarWist : Bool)
  /-- aj: valse claim over de levensduur. -/
  | aj_levensduur (isWaar : Bool)
  /-- ak: een zaak repareerbaar noemen. -/
  | ak_repareerbaar (isWaar : Bool)
  /-- al: aanzetten tot eerder vervangen van verbruiksgoederen, zoals inkt. -/
  | al_vervangen (technischNodig : Bool)
  /-- am: verzwijgen dat onderdelen van een ander de werking aantasten, of dat ten onrechte beweren. -/
  | am_onderdelenVanAnder (verzwegenOfOnwaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:193g: valt het gedrag onder de lijst? Zo ja, dan is het "onder alle omstandigheden" misleidend. -/
@[artikel "6:193g"]
def ZwarteLijst.misleidend : ZwarteLijst → Bool
  | .a_gedragscode w | .c_codeErkend w | .g_valseHaast w | .i_legaal w | .l_gevaar w | .o_opheffing w | .q_genezing w | .w_service w | .aj_levensduur w | .ak_repareerbaar w => !w
  | .b_label t => !t
  | .d_aanbevolen w v => !(w && v)
  | .e_lokvoorraad v g => v && !g
  | .f_lokken w a => w && a
  | .h_andereTaal g => !g
  | .k_advertorial h => !h
  | .m_nabootsing d w => d && !w
  | .n_piramide b n => b && n
  | .r_markt w b => !w && b
  | .s_prijsvraag t => !t
  | .t_gratis o => !o
  | .u_factuur b => !b
  | .x_betaaldeRangschikking b g => b && !g
  | .y_tickets o => o
  | .z_beoordelingen s => !s
  | .ab_keurmerk r o => !(r.any (·.voldoet) || o)
  | .ac_milieuclaim m e => m.generiek && !e
  | .ad_geheel m d => m.claim && d
  | .ah_onnodigeUpdate f => f
  | .ai_ingebouwdeSlijtage w => w
  | .al_vervangen t => !t
  | .am_onderdelenVanAnder v => v
  | .j_wettelijkRecht | .p_kansspel | .v_alsConsument | .aa_valseBeoordelingen | .ae_compensatie | .af_wettelijkeEis | .ag_slechteUpdate => true

/-- **"Groen" zonder uitleg mag niet, "dit flesje is van 100% gerecycled plastic" wel.** CO₂-compensatie als argument mag nooit, hoe goed onderbouwd ook. Een zelfbedacht keurmerk zonder onafhankelijke controle ook niet. -/
theorem art6_193g_groen (e : Bool) : (ZwarteLijst.ac_milieuclaim { commercieel := true, gunstigEffect := true } false).misleidend = true ∧ (ZwarteLijst.ac_milieuclaim { commercieel := true, gunstigEffect := true, gespecificeerd := true } e).misleidend = false ∧
    ZwarteLijst.ae_compensatie.misleidend = true ∧ (ZwarteLijst.ab_keurmerk (some ⟨true, true, true, true, true, false⟩) false).misleidend = true ∧ (ZwarteLijst.ab_keurmerk none true).misleidend = false := by cases e <;> decide

/-- **"Gratis" met alleen verzendkosten mag, "nog één op voorraad" als dat niet waar is niet, en een echte opheffingsuitverkoop wel.** -/
theorem art6_193g_winkel : (ZwarteLijst.t_gratis true).misleidend = false ∧ (ZwarteLijst.t_gratis false).misleidend = true ∧ (ZwarteLijst.g_valseHaast false).misleidend = true ∧ (ZwarteLijst.o_opheffing true).misleidend = false ∧
    (ZwarteLijst.x_betaaldeRangschikking true true).misleidend = false := by decide

/-! ## Agressie (art. 6:193h en 6:193i) -/

/-- Wat meetelt bij het oordeel of een praktijk agressief is (art. 6:193h lid 2). -/
@[artikel "6:193h" 2]
inductive Agressieomstandigheid where
  /-- a -/ | tijdstipPlaatsAardOfVasthoudendheid
  /-- b -/ | dreigendOfGrof
  /-- c: tegenslag die het oordeel van de consument beperkt. `handelaarWist` en met het oogmerk hem te beïnvloeden. -/
  | uitbuitenTegenslag (handelaarWist : Bool)
  /-- d: bezwarende of disproportionele niet-contractuele belemmeringen, bijvoorbeeld bij opzeggen. -/
  | belemmering
  /-- e -/ | dreigenMetOnwettigeMaatregel
  deriving DecidableEq, Repr

@[artikel "6:193h" 2]
def Agressieomstandigheid.teltMee : Agressieomstandigheid → Bool
  | .uitbuitenTegenslag w => w
  | _ => true

/-- Druk op de consument (art. 6:193h lid 1). Ongepaste beïnvloeding is uitbuiten van een machtspositie, ook zonder geweld of dreiging (art. 6:193a lid 1 onder h). -/
@[artikel "6:193h" 1, artikel "6:193a" 1]
structure Druk where
  intimidatieDwangOfOngepasteBeinvloeding : Bool
  /-- De keuzevrijheid of vrijheid van handelen wordt of kan aanzienlijk worden beperkt, gelet op de omstandigheden van lid 2 (oordeel). -/
  vrijheidAanzienlijkBeperkt : Bool
  anderBesluit : Bool
  deriving DecidableEq, Repr

@[artikel "6:193h" 1]
def Druk.agressief (d : Druk) : Bool := d.intimidatieDwangOfOngepasteBeinvloeding && d.vrijheidAanzienlijkBeperkt && d.anderBesluit

/-- Praktijken die onder alle omstandigheden agressief zijn (art. 6:193i). -/
@[artikel "6:193i"]
inductive AgressieveLijst where
  /-- a: doen denken dat de consument het pand niet mag verlaten zonder overeenkomst. -/
  | a_nietWeg
  /-- b: een verzoek negeren om het huis te verlaten of weg te blijven. `rechtmatigInvorderen`: voor zover wettelijk gerechtvaardigd, om een contractuele verplichting te doen naleven. -/
  | b_blijvenZitten (rechtmatigInvorderen : Bool)
  /-- c: hardnekkig en ongewenst aandringen op afstand. -/
  | c_aandringen (hardnekkigEnOngewenst rechtmatigInvorderen : Bool)
  /-- d: bij een verzekeringsclaim om irrelevante stukken vragen of stelselmatig niet antwoorden, om de consument af te houden. -/
  | d_verzekering (metDieBedoeling : Bool)
  /-- e: kinderen rechtstreeks aanzetten tot kopen of tot zeuren. -/
  | e_kinderen
  /-- f: betaling, terugzending of bewaring vragen van wat niet is besteld. -/
  | f_ongevraagd (gevraagdDoorConsument : Bool)
  /-- g: zeggen dat de baan of het inkomen van de handelaar op het spel staat. -/
  | g_medelijden
  /-- h: bedrieglijk een prijs voorspiegelen die er niet is of die geld kost. -/
  | h_prijsGewonnen (prijsBestaat kostGeld : Bool)
  deriving DecidableEq, Repr

@[artikel "6:193i"]
def AgressieveLijst.agressief : AgressieveLijst → Bool
  | .a_nietWeg | .e_kinderen | .g_medelijden => true
  | .b_blijvenZitten i => !i
  | .c_aandringen h i => h && !i
  | .d_verzekering b => b
  | .f_ongevraagd g => !g
  | .h_prijsGewonnen b k => !b || k

/-- **Een incassobureau mag blijven bellen over een echte schuld, een verkoper niet.** En "u heeft gewonnen, bel dit betaalnummer" mag nooit, ook niet als er echt een prijs is. -/
theorem art6_193i_bellen : (AgressieveLijst.c_aandringen true true).agressief = false ∧ (AgressieveLijst.c_aandringen true false).agressief = true ∧ (AgressieveLijst.h_prijsGewonnen true true).agressief = true ∧ (AgressieveLijst.h_prijsGewonnen true false).agressief = false := by decide

/-! ## Oneerlijk en onrechtmatig (art. 6:193b) -/

/-- Waarom een praktijk oneerlijk is (art. 6:193b lid 2 en 3). -/
@[artikel "6:193b" 2, artikel "6:193b" 3]
inductive Oneerlijkheidsgrond where
  /-- Lid 2: in strijd met professionele toewijding, waarbij het vermogen om geïnformeerd te besluiten merkbaar is of kan zijn beperkt. -/
  | algemeen (strijdMetToewijding vermogenBeperkt anderBesluit : Bool)
  | informatie (i : Verkoopinformatie)
  | bijzonder (b : BijzondereMisleiding)
  | omissie (l : Informatielot) (essentieel anderBesluit : Bool)
  | zwarteLijst (z : ZwarteLijst)
  | druk (d : Druk)
  | agressieveLijst (a : AgressieveLijst)
  /-- Lid 4: gangbare en rechtmatige reclame met overdreven uitspraken die niemand letterlijk neemt. -/
  | overdrijving
  deriving DecidableEq, Repr

/-- Lid 3 onder a: misleidend volgens art. 6:193c–6:193g. -/
@[artikel "6:193b" 3]
def Oneerlijkheidsgrond.misleidend : Oneerlijkheidsgrond → Bool
  | .informatie i => i.misleidend
  | .bijzonder b => b.misleidend
  | .omissie l e a => l.misleidendeOmissie e a
  | .zwarteLijst z => z.misleidend
  | _ => false

/-- Lid 3 onder b: agressief volgens art. 6:193h en 6:193i. -/
@[artikel "6:193b" 3]
def Oneerlijkheidsgrond.agressief : Oneerlijkheidsgrond → Bool
  | .druk d => d.agressief
  | .agressieveLijst a => a.agressief
  | _ => false

/-- Art. 6:193b lid 2–4: is de praktijk oneerlijk? -/
@[artikel "6:193b" 2, artikel "6:193b" 3, artikel "6:193b" 4]
def Oneerlijkheidsgrond.oneerlijk (g : Oneerlijkheidsgrond) : Bool := g.misleidend || g.agressief || match g with
  | .algemeen s v a => s && v && a
  | _ => false

/-- **Bij de zwarte lijst hoeft niemand te bewijzen dat een consument erin trapte.** Buiten de lijst moet de praktijk het besluit van de gemiddelde consument kunnen beïnvloeden. "Red Bull geeft je vleugels" is overdrijving en niet oneerlijk. -/
theorem art6_193b_zonderEffect (o m s v b w : Bool) : (Oneerlijkheidsgrond.zwarteLijst .aa_valseBeoordelingen).oneerlijk = true ∧ (Oneerlijkheidsgrond.informatie ⟨o, m, false⟩).oneerlijk = false ∧ (Oneerlijkheidsgrond.algemeen s v false).oneerlijk = false ∧
    (Oneerlijkheidsgrond.druk ⟨b, w, false⟩).oneerlijk = false ∧ Oneerlijkheidsgrond.overdrijving.oneerlijk = false := by
  simp [Oneerlijkheidsgrond.oneerlijk, Oneerlijkheidsgrond.misleidend, Oneerlijkheidsgrond.agressief, Verkoopinformatie.misleidend, Druk.agressief, ZwarteLijst.misleidend]

/-- Een praktijk van een bepaalde partij (art. 6:193a lid 1 en 3 en 6:193b lid 1). -/
@[artikel "6:193a" 1, artikel "6:193a" 3, artikel "6:193b" 1]
structure Handelspraktijk where
  van : Partij
  /-- Hij handelt ten behoeve van een handelaar, zoals een ingehuurde influencer. -/
  voorHandelaar : Bool := false
  verbandMetVerkoop : Bool := true
  aanConsumenten : Bool := true
  /-- Lid 3: het gaat om het gehalte of de keuring van goederen van edelmetaal. -/
  edelmetaal : Bool := false
  grond : Oneerlijkheidsgrond
  deriving DecidableEq, Repr

/-- Art. 6:193b lid 1: handelt de handelaar onrechtmatig jegens de consument? -/
@[artikel "6:193b" 1, artikel "6:193a" 3]
def Handelspraktijk.onrechtmatig (h : Handelspraktijk) : Bool := art6_193a_handelspraktijk h.van h.voorHandelaar h.verbandMetVerkoop h.aanConsumenten && !h.edelmetaal && h.grond.oneerlijk

/-- **Een influencer die zegt dat een product gratis was terwijl hij betaald kreeg, handelt onrechtmatig; een tevreden klant met hetzelfde bericht niet**, want die is geen handelaar en handelt ook niet voor een. -/
theorem art6_193b_influencer (g : Oneerlijkheidsgrond) (h : g.oneerlijk = true) : (Handelspraktijk.mk ⟨true, false⟩ true true true false g).onrechtmatig = true ∧ (Handelspraktijk.mk ⟨true, false⟩ false true true false g).onrechtmatig = false := by
  simp [Handelspraktijk.onrechtmatig, art6_193a_handelspraktijk, Partij.handelaar, h]

/-- Voor wie de gemiddelde consument staat (art. 6:193a lid 2). -/
@[artikel "6:193a" 2]
inductive Doelgroep where
  | iedereen
  /-- De groep waarop de handelaar zich richt. -/
  | gericht (groep : String)
  /-- Een groep die door beperking, leeftijd of goedgelovigheid bijzonder vatbaar is, wat de handelaar redelijkerwijs kon voorzien. -/
  | vatbaar (groep : String) (voorzienbaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:193a lid 2: van welke groep telt het gemiddelde lid? `none`: van alle consumenten. -/
@[artikel "6:193a" 2]
def Doelgroep.maatgevend : Doelgroep → Option String
  | .iedereen => none
  | .gericht g => some g
  | .vatbaar g v => if v then some g else none

/-- **Reclame die volwassenen doorzien, kan voor kinderen misleidend zijn**, als de handelaar wist dat zij keken. -/
theorem art6_193a_lid2_kinderen : (Doelgroep.vatbaar "kinderen" true).maatgevend = some "kinderen" ∧ (Doelgroep.vatbaar "kinderen" false).maatgevend = Doelgroep.iedereen.maatgevend := by decide

/-! ## Bewijs en gevolgen (art. 6:193j) -/

/-- Art. 6:193j lid 1: ligt de bewijslast voor de juistheid en volledigheid van zijn informatie bij de handelaar? `passend`: dat lijkt passend, gelet op de omstandigheden en de belangen van de partijen (oordeel). Dit is een "andere verdeling" volgens art. 150 Rv. -/
@[artikel "6:193j" 1]
def art6_193j_handelaarBewijst (vorderingOpGrondVanAfdeling passend : Bool) : Bool := vorderingOpGrondVanAfdeling && passend

/-- Art. 6:193j lid 2: is hij voor de schade aansprakelijk? Ja, tenzij hij bewijst dat de daad niet aan zijn schuld is te wijten en ook niet op een andere grond voor zijn rekening komt. -/
@[artikel "6:193j" 2]
def Handelspraktijk.aansprakelijk (h : Handelspraktijk) (schade bewijstGeenSchuld bewijstNietVoorRekening : Bool) : Bool := h.onrechtmatig && schade && !(bewijstGeenSchuld && bewijstNietVoorRekening)

/-- Art. 6:193j lid 3: een overeenkomst die als gevolg van de praktijk tot stand kwam, is vernietigbaar. -/
@[artikel "6:193j" 3]
def Handelspraktijk.overeenkomst (h : Handelspraktijk) (gevolgDaarvan : Bool) : Geldigheid := if h.grond.oneerlijk && gevolgDaarvan then .vernietigbaar else .geldig

/-- De schadevergoeding is die van art. 6:162, met een omgekeerde bewijslast voor de toerekening. -/
theorem art6_193j_alsArt6_162 (h : Handelspraktijk) (s g r : Bool) : h.aansprakelijk s g r = art6_162_lid1_schadevergoeding { strijdMetWettelijkePlicht := h.onrechtmatig } (art6_162_lid3_toerekenbaar (!g) (!r)) s := by
  simp only [Handelspraktijk.aansprakelijk, art6_162_lid1_schadevergoeding, art6_162_lid2_onrechtmatig, art6_162_lid3_toerekenbaar]
  generalize h.onrechtmatig = o
  cases o <;> cases s <;> cases g <;> cases r <;> rfl

/-- **Wie door een valse opheffingsuitverkoop een bank kocht, heeft drie jaar om de koop te vernietigen**, vanaf de dag waarop hij dat kon (art. 3:52 lid 1 onder d). -/
theorem art6_193j_bank (h : Handelspraktijk) (d op : Dag) (hg : h.grond.oneerlijk = true) (ho : op ≤ termijnEinde d 3) : h.overeenkomst true = .vernietigbaar ∧ h.overeenkomst false = .geldig ∧
    Vernietigingspoging.slaagt { weg := .verklaring { partijen := true }, grond := .andere (some d), op := op } = true := by
  refine ⟨by simp [Handelspraktijk.overeenkomst, hg], by simp [Handelspraktijk.overeenkomst], ?_⟩
  simp [Vernietigingspoging.slaagt, Vernietigingspoging.vervallen, Vernietigingspoging.bevestigingen, Vernietigingspoging.nadeelOpgeheven, Vernietigingspoging.laatsteDag_gewoon, Partijkring.volledig, Zijdigheid.medePartij, isVerjaard, Vernietigingsgrond.laatsteDag, Vernietigingsgrond.begint, ho]

/-- **Tegen misleiding kan het hof een rectificatie bevelen, tegen agressie niet** (art. 3:305d lid 1 onder c). Het staken van de overtreding kan bij allebei; de rectificatie komt daar bij misleiding bij ("tevens"). -/
theorem art3_305d_rectificatie (g : Oneerlijkheidsgrond) (h : g.agressief = true) : let verzoek (g : Oneerlijkheidsgrond) : Hofverzoek := { overtreding := g.oneerlijk, misleidend := g.misleidend, bevolen := [.staken] }
    (verzoek g).mogelijk .rectificatie = false ∧ (verzoek g).mogelijk .staken = true ∧ (verzoek (.zwarteLijst .aa_valseBeoordelingen)).mogelijk .rectificatie = true := by
  have hm : g.misleidend = false := by cases g <;> simp_all [Oneerlijkheidsgrond.agressief, Oneerlijkheidsgrond.misleidend]
  have hl : (Oneerlijkheidsgrond.zwarteLijst .aa_valseBeoordelingen).misleidend = true := rfl
  simp [Hofverzoek.mogelijk, Hofverzoek.toegang, Hofverzoek.bevelsgrond, Overleg.genoeg, hm, Oneerlijkheidsgrond.oneerlijk, h, hl]

/-- **Wie zijn gelijk moet bewijzen, wint niet bij twijfel**: de handelaar draagt de bewijslast alleen bij een vordering volgens deze afdeling. Welke omstandigheden bij agressie tellen, staat in de wet; dat een handelaar niets wist van het verdriet van zijn klant,
helpt hem. -/
theorem art6_193j_en_h (p : Bool) : art6_193j_handelaarBewijst true p = p ∧ art6_193j_handelaarBewijst false p = false ∧ (Agressieomstandigheid.uitbuitenTegenslag false).teltMee = false ∧ Agressieomstandigheid.belemmering.teltMee = true := by simp [art6_193j_handelaarBewijst, Agressieomstandigheid.teltMee]

/-! ## De voorwaarden van de lijsten -/

/-- **Een ware bewering staat niet op de zwarte lijst, een onware wel.** Een keurmerk met toestemming mag, een aanbeveling alleen als zij klopt én aan de voorwaarden is voldaan. -/
theorem art6_193g_beweringen (w : Bool) : (ZwarteLijst.b_label w).misleidend = !w ∧ (ZwarteLijst.d_aanbevolen true w).misleidend = !w ∧ (ZwarteLijst.d_aanbevolen w true).misleidend = !w ∧ (ZwarteLijst.h_andereTaal w).misleidend = !w ∧ (ZwarteLijst.k_advertorial w).misleidend = !w ∧
    (ZwarteLijst.s_prijsvraag w).misleidend = !w ∧ (ZwarteLijst.u_factuur w).misleidend = !w ∧ (ZwarteLijst.z_beoordelingen w).misleidend = !w ∧ (ZwarteLijst.al_vervangen w).misleidend = !w := by cases w <;> decide

/-- **Waar de lijst twee dingen eist, is één niet genoeg.** Lokken met een prijs is verboden bij een verzwegen tekort; nabootsen als het doelbewust en onwaar is; een piramide als er betaald wordt voor het aanbrengen; onjuiste marktinformatie als
zij de consument slechtere voorwaarden moet laten aanvaarden. -/
theorem art6_193g_beideEisen (a b : Bool) : ((ZwarteLijst.e_lokvoorraad a b).misleidend = true ↔ a = true ∧ b = false) ∧ ((ZwarteLijst.f_lokken a b).misleidend = true ↔ a = true ∧ b = true) ∧ ((ZwarteLijst.m_nabootsing a b).misleidend = true ↔ a = true ∧ b = false) ∧
    ((ZwarteLijst.n_piramide a b).misleidend = true ↔ a = true ∧ b = true) ∧ ((ZwarteLijst.r_markt a b).misleidend = true ↔ a = false ∧ b = true) := by cases a <;> cases b <;> decide

/-- **Een milieuclaim is er alleen in reclame, vrijwillig, en met een gunstig effect.** Een verplicht energielabel valt erbuiten; "100% groen" over een product waarvan alleen de doos is gerecycled niet. -/
theorem art6_193a_milieuclaim : let m : Milieuboodschap := { commercieel := true, gunstigEffect := true }
    m.claim = true ∧ ({ m with commercieel := false } : Milieuboodschap).claim = false ∧ ({ m with wettelijkVerplicht := true } : Milieuboodschap).claim = false ∧ ({ m with gunstigEffect := false } : Milieuboodschap).claim = false ∧
    (ZwarteLijst.ad_geheel m true).misleidend = true ∧ (ZwarteLijst.ad_geheel m false).misleidend = false ∧ (ZwarteLijst.ad_geheel { m with commercieel := false } true).misleidend = false := by decide

/-- **Juiste informatie kan misleiden, en onjuiste informatie is al genoeg**, als het besluit erdoor kan veranderen (art. 6:193c lid 1). -/
theorem art6_193c_eenVanBeide (o m : Bool) : (Verkoopinformatie.mk o m true).misleidend = false ↔ o = false ∧ m = false := by cases o <;> cases m <;> decide

/-- **Een ander recept onder dezelfde naam moet te rechtvaardigen zijn, en een irrelevant voordeel is er een dat niet uit het product komt** (art. 6:193c lid 2 onder c en e). -/
theorem art6_193c_receptEnVoordeel (a b : Bool) : ((BijzondereMisleiding.andereSamenstelling a b).misleidend = true ↔ a = true ∧ b = false) ∧ ((BijzondereMisleiding.irrelevantVoordeel a b).misleidend = true ↔ a = true ∧ b = false) := by cases a <;> cases b <;> decide

/-- **Een deurverkoper moet weg als de bewoner dat vraagt, een deurwaarder met een echte vordering niet meteen; en voor wat je niet bestelde, hoef je niet te betalen.** -/
theorem art6_193i_deur (b : Bool) : (AgressieveLijst.b_blijvenZitten b).agressief = !b ∧ (AgressieveLijst.f_ongevraagd b).agressief = !b := by cases b <;> decide

end Wetgeving.BurgerlijkWetboek
