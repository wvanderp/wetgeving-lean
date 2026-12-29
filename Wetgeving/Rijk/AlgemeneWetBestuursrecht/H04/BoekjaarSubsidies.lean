import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Jaarrekening
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Beslistermijn
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Subsidievaststelling
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Toezicht

/-!
# Awb, afdeling 4.2.8 (art. 4:58–4:80): per boekjaar verstrekte subsidies aan rechtspersonen

Bron: BWBR0005537, toestand 2026-12-17.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>

Deze afdeling geldt alleen als zij van toepassing is verklaard (art. 4:58). Zij vult afdeling 4.2.1–4.2.7 aan.
-/

namespace Wetgeving.Awb

open Wetgeving.Kalender (jarenLater maandenLater)

/-! ## Paragraaf 4.2.8.1: inleidende bepalingen -/

/-- Art. 4:58: de afdeling geldt door een wettelijk voorschrift of besluit van het bestuursorgaan, of door aanwijzing
van de subsidie bij algemene maatregel van bestuur. -/
@[artikel "4:58" 1, artikel "4:58" 2]
def afdeling4_2_8_geldt (perBoekjaar bijVoorschriftOfBesluit aangewezenBijAmvb : Bool) : Bool :=
  (perBoekjaar && bijVoorschriftOfBesluit) || aangewezenBijAmvb

/-- Art. 4:59: een subsidietoezichthouder heeft de bevoegdheden van titel 5.2, behalve het onderzoeken van zaken (art.
5:18) en van vervoermiddelen (art. 5:19). -/
@[artikel "4:59" 1, artikel "4:59" 2]
def art4_59_heeftBevoegdheid (aangewezen : Bool) : Toezichtbevoegdheid → Bool
  | .zakenOnderzoeken | .vervoermiddelOnderzoeken => false
  | _ => aangewezen

/-! ## Paragraaf 4.2.8.2: de aanvraag -/

/-- Art. 4:60: de aanvraag is op tijd: uiterlijk dertien weken voor de aanvang van het boekjaar. Dit is een
teruggerekende termijn, dus de Algemene termijnenwet verschuift haar niet. -/
@[artikel "4:60"]
def art4_60_tijdig (andersBepaald : Option Dag) (aanvangBoekjaar ingediend : Dag) : Bool :=
  decide (ingediend + weken 13 ≤ aanvangBoekjaar) && andersBepaald.isNone || andersBepaald.any (ingediend ≤ ·)

/-- De begroting bij de aanvraag (art. 4:63). -/
@[artikel "4:63"]
structure Art4_63_Begroting where
  /-- Lid 1: de geraamde inkomsten en uitgaven voor de activiteiten. -/
  geraamdeInkomstenEnUitgaven : Bool
  /-- Lid 2: elke post is apart toegelicht. -/
  postenToegelicht : Bool
  /-- Lid 3: vergelijking met de lopende begroting en de realisatie van het jaar daarvoor. -/
  vergelijking : Bool
  deriving DecidableEq, Repr

/-- Art. 4:63: de begroting voldoet. De vergelijking hoeft niet als er nog niet eerder subsidie was. -/
@[artikel "4:63" 1, artikel "4:63" 2, artikel "4:63" 3]
def Art4_63_Begroting.voldoet (nietEerderSubsidie : Bool) (b : Art4_63_Begroting) : Bool :=
  b.geraamdeInkomstenEnUitgaven && b.postenToegelicht && (nietEerderSubsidie || b.vergelijking)

/-- Het activiteitenplan (art. 4:62). -/
@[artikel "4:62"]
structure Art4_62_Activiteitenplan where
  activiteiten : Bool
  doelstellingen : Bool
  /-- Per activiteit de personele en materiële middelen. -/
  middelenPerActiviteit : Bool
  deriving DecidableEq, Repr

@[artikel "4:62"]
def Art4_62_Activiteitenplan.voldoet (p : Art4_62_Activiteitenplan) : Bool :=
  p.activiteiten && p.doelstellingen && p.middelenPerActiviteit

/-- Het financiële stuk bij een eerste aanvraag (art. 4:64 lid 1 onder b). -/
@[artikel "4:64" 1]
inductive Art4_64_Financieel where
  /-- "de laatst opgemaakte jaarrekening als bedoeld in artikel 361 van Boek 2", met de onderdelen die zij bevat. -/
  | jaarrekening (onderdelen : List BurgerlijkWetboek.Jaarrekeningstuk)
  /-- Balans en staat van baten en lasten, met toelichting. -/
  | balansEnStaat
  /-- Een verslag over de financiële positie. `andereOntbreken`: de andere bescheiden zijn er niet. -/
  | verslagPositie (andereOntbreken : Bool)
  | geen
  deriving DecidableEq, Repr

/-- Art. 4:64 lid 1 onder b: dit stuk volstaat. Een jaarrekening bevat een balans, een rekening over het resultaat en een toelichting. -/
@[artikel "4:64" 1]
def Art4_64_Financieel.voldoet : Art4_64_Financieel → Bool
  | .jaarrekening o => o.contains .balans && (o.contains .winstEnVerliesrekening || o.contains .exploitatierekening) && o.contains .toelichting
  | .balansEnStaat => true
  | .verslagPositie a => a
  | .geen => false

/-- **Elke jaarrekening volgens art. 2:361 BW is goed genoeg voor de subsidie**, ook die van een stichting met een exploitatierekening. -/
theorem art4_64_jaarrekeningBW (r : BurgerlijkWetboek.Rechtsvorm) (e c : Bool) :
    (Art4_64_Financieel.jaarrekening (BurgerlijkWetboek.art2_361_jaarrekening r e c)).voldoet = true := by
  cases r <;> cases e <;> cases c <;> decide

/-- De extra stukken bij een eerste aanvraag (art. 4:64). -/
@[artikel "4:64"]
structure Art4_64_Stukken where
  /-- Lid 1 onder a: oprichtingsakte of laatste statuten. -/
  akteOfStatuten : Bool
  /-- Lid 1 onder b. -/
  financieelStuk : Art4_64_Financieel
  /-- Lid 2: wie de verklaring gaf; het moet een accountant zijn als bedoeld in art. 2:393 lid 1 BW. -/
  verklaringVan : Option BurgerlijkWetboek.Controleur
  deriving DecidableEq, Repr

/-- Een aanvraag om een boekjaarsubsidie. -/
@[artikel "4:61", artikel "4:64", artikel "4:65"]
structure Boekjaaraanvraag where
  activiteitenplan : Option Art4_62_Activiteitenplan
  /-- Art. 4:61 lid 1 onder a: aan een plan is redelijkerwijs geen behoefte. -/
  geenBehoefteAanPlan : Bool := false
  begroting : Option Art4_63_Begroting
  /-- Art. 4:61 lid 1 onder b: de begroting is voor het bedrag niet van belang. -/
  begrotingNietVanBelang : Bool := false
  nietEerderSubsidie : Bool := false
  /-- Art. 4:61 lid 2: er is een egalisatiereserve, en is de omvang vermeld? -/
  egalisatiereserve : Bool := false
  omvangReserveVermeld : Bool := false
  /-- Art. 4:64 lid 1: de aanvrager is krachtens publiekrecht ingesteld. -/
  publiekrechtelijk : Bool := false
  /-- Art. 4:64 lid 1: voor het vorige jaar is geen subsidie aangevraagd. -/
  vorigJaarGeenAanvraag : Bool := false
  stukken : Art4_64_Stukken := ⟨false, .geen, none⟩
  /-- Art. 4:64 lid 3: vrijstelling of ontheffing van de accountantsverklaring. -/
  vrijVanAccountant : Bool := false
  /-- Art. 4:65: voor dezelfde uitgaven is ook elders subsidie gevraagd, en is dat met de stand van zaken gemeld? -/
  elders : Bool := false
  eldersGemeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:64: de extra stukken zijn nodig. -/
@[artikel "4:64" 1]
def Boekjaaraanvraag.extraStukkenNodig (a : Boekjaaraanvraag) : Bool := !a.publiekrechtelijk && a.vorigJaarGeenAanvraag

/-- Art. 4:61–4:65: de aanvraag is compleet. -/
@[artikel "4:61" 1, artikel "4:61" 2, artikel "4:64" 1, artikel "4:64" 2, artikel "4:64" 3, artikel "4:65"]
def Boekjaaraanvraag.compleet (a : Boekjaaraanvraag) : Bool :=
  (a.geenBehoefteAanPlan || a.activiteitenplan.any (·.voldoet)) &&
  (a.begrotingNietVanBelang || a.begroting.any (·.voldoet a.nietEerderSubsidie)) &&
  (!a.egalisatiereserve || a.omvangReserveVermeld) &&
  (!a.extraStukkenNodig || (a.stukken.akteOfStatuten && a.stukken.financieelStuk.voldoet &&
    (a.stukken.verklaringVan.any (·.bevoegd) || a.vrijVanAccountant))) &&
  (!a.elders || a.eldersGemeld)

/-- **Een verklaring van de eigen boekhouder maakt de aanvraag niet compleet**, tenzij het bestuursorgaan vrijstelling gaf. -/
theorem art4_64_boekhouder (a : Boekjaaraanvraag) (hn : a.extraStukkenNodig = true) (hv : a.vrijVanAccountant = false)
    (h : a.stukken.verklaringVan = some .ander) : a.compleet = false := by
  simp [Boekjaaraanvraag.compleet, hn, hv, h, BurgerlijkWetboek.Controleur.bevoegd]

/-! ## Paragraaf 4.2.8.3: de subsidieverlening -/

/-- Een verlening voor een of meer boekjaren (art. 4:66 en 4:67). -/
@[artikel "4:66", artikel "4:67"]
structure Boekjaarverlening where
  /-- Art. 4:66: een rechtspersoon met volledige rechtsbevoegdheid. -/
  volledigRechtsbevoegd : Bool
  boekjaren : Nat
  /-- Art. 4:67 lid 2: de verplichting om periodiek gegevens te verstrekken is opgelegd. -/
  periodiekeGegevens : Bool := false
  /-- Art. 4:67 lid 3: de beschikking vermeldt welke gegevens en wanneer. -/
  gegevensEnTijdstippenVermeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:66 en 4:67: de verlening mag zo worden gegeven. -/
@[artikel "4:66", artikel "4:67" 1, artikel "4:67" 2, artikel "4:67" 3]
def Boekjaarverlening.toegestaan (v : Boekjaarverlening) : Bool :=
  v.volledigRechtsbevoegd && decide (1 ≤ v.boekjaren) &&
    (v.boekjaren == 1 || (v.periodiekeGegevens && v.gegevensEnTijdstippenVermeld))

/-- Een natuurlijke persoon of een vereniging met beperkte rechtsbevoegdheid krijgt geen boekjaarsubsidie. -/
theorem art4_66_geenRechtsbevoegdheid (v : Boekjaarverlening) (h : v.volledigRechtsbevoegd = false) :
    v.toegestaan = false := by simp [Boekjaarverlening.toegestaan, h]

/-! ## Paragraaf 4.2.8.4: verplichtingen van de ontvanger -/

/-- Art. 4:68: het boekjaar is het kalenderjaar, tenzij anders is bepaald. Geeft de eerste en de laatste dag. -/
@[artikel "4:68"]
def art4_68_boekjaar (jaar : Nat) (andersBepaald : Option (Dag × Dag)) : Dag × Dag :=
  andersBepaald.getD (Datum.nr ⟨jaar, 1, 1⟩, Datum.nr ⟨jaar, 12, 31⟩)

/-- Art. 4:69 lid 2: administratie en bescheiden worden zeven jaar bewaard. Het artikel noemt geen begin; hier is dat
het einde van het boekjaar. Een andere lezing telt per stuk vanaf de dag waarop het ontstond. -/
@[artikel "4:69" 2]
def art4_69_lid2_bewarenTot (eindBoekjaar : Dag) : Dag := jarenLater eindBoekjaar 7

/-- Art. 4:69: de administratie voldoet op dag `nu`. `inzichtelijk`: rechten, verplichtingen, betalingen en ontvangsten
zijn eruit na te gaan (lid 1). -/
@[artikel "4:69" 1, artikel "4:69" 2]
def art4_69_voldaan (inzichtelijk bewaard : Bool) (eindBoekjaar nu : Dag) : Bool :=
  inzichtelijk && (bewaard || decide (art4_69_lid2_bewarenTot eindBoekjaar < nu))

/-- Art. 4:70: aanmerkelijke (dreigende) verschillen met de begroting worden onverwijld gemeld, met de oorzaak. -/
@[artikel "4:70"]
def art4_70_voldaan (aanmerkelijkVerschil onverwijldGemeld oorzaakVermeld : Bool) : Bool :=
  !aanmerkelijkVerschil || (onverwijldGemeld && oorzaakVermeld)

/-- Handelingen waarvoor toestemming kan zijn vereist (art. 4:71 lid 1). -/
@[artikel "4:71" 1]
inductive Art4_71_Handeling where
  /-- a: een rechtspersoon oprichten of daarin deelnemen. -/
  | rechtspersoonOprichtenOfDeelnemen
  /-- b -/
  | statutenWijzigen
  /-- c: registergoederen verwerven, vervreemden of bezwaren, mede met subsidiegeld verworven of bekostigd. -/
  | registergoederen (medeUitSubsidie : Bool)
  /-- d: overeenkomsten daarover, of over huur, verhuur of pacht, met hetzelfde verband met de subsidie. -/
  | overeenkomstRegistergoederen (medeUitSubsidie : Bool)
  /-- e -/
  | kredietOfGeldlening
  /-- f: zekerheid, borgtocht, hoofdelijkheid of sterkmaking. -/
  | zekerheidOfBorg
  /-- g -/
  | fondsenEnReserveringen
  /-- h: tarieven voor prestaties in de gewone uitoefening van de gesubsidieerde activiteiten. -/
  | tarieven
  /-- i -/
  | rechtspersoonOntbinden
  /-- j: eigen aangifte van faillissement of aanvraag van surseance. -/
  | faillissementOfSurseance
  deriving DecidableEq, Repr

/-- Art. 4:71 lid 1: toestemming is nodig als dat voor deze handeling is bepaald. -/
@[artikel "4:71" 1]
def art4_71_toestemmingNodig (bepaaldVoor : Art4_71_Handeling → Bool) (h : Art4_71_Handeling) : Bool :=
  bepaaldVoor h && match h with
    | .registergoederen s | .overeenkomstRegistergoederen s => s
    | _ => true

/-- Art. 4:71 lid 2 en 3: de laatste dag om te beslissen: vier weken, met eenmaal ten hoogste vier weken verdaging. Lid
4 verklaart paragraaf 4.1.3.3 van toepassing: blijft een beslissing uit, dan is de toestemming van rechtswege gegeven
(`BeschikkingVanRechtswege.lean`). -/
@[artikel "4:71" 2, artikel "4:71" 3]
def art4_71_uitersteDag (ontvangen : Dag) (verdaagdDagen : Nat) : Option Dag :=
  AlgemeneTermijnenwet.einddag ontvangen (.dagen (weken 4 + min verdaagdDagen (weken 4)))

/-- Art. 4:71 lid 4: op het verzoek om toestemming is paragraaf 4.1.3.3 van toepassing. -/
@[artikel "4:71" 4]
def art4_71_lid4_vanRechtswege : Bool := true

/-- De egalisatiereserve (art. 4:72). Bedragen in euro; de stand kan negatief zijn. -/
@[artikel "4:72"]
structure Egalisatiereserve where
  /-- Lid 1: het vormen ervan is bij wettelijk voorschrift of bij de verlening bepaald. -/
  bepaald : Bool
  stand : Int
  deriving DecidableEq, Repr

/-- Art. 4:72 lid 2 en 4: de stand na een boekjaar: een overschot komt erbij, een tekort gaat eraf, en de genoten rente
wordt toegevoegd. -/
@[artikel "4:72" 1, artikel "4:72" 2, artikel "4:72" 4]
def Egalisatiereserve.naBoekjaar (r : Egalisatiereserve) (vastgesteld werkelijkeKosten rente : Nat) :
    Egalisatiereserve :=
  if r.bepaald then { r with stand := r.stand + (vastgesteld : Int) - werkelijkeKosten + rente } else r

/-- Art. 4:72 lid 3: de reserve is belegd volgens de norm: zo hoog rentend en zo veilig als redelijkerwijs mogelijk. -/
@[artikel "4:72" 3]
def art4_72_lid3_belegging (zoHoogRentendMogelijk zoVeiligMogelijk : Bool) : Bool :=
  zoHoogRentendMogelijk && zoVeiligMogelijk

/-- Art. 4:72 lid 5: de vergoeding over de reserve, naar evenredigheid van het aandeel van de subsidie (`uitSubsidie` op
`totaal`), bij de gebeurtenissen van art. 4:41 lid 2 onder c, d en e. -/
@[artikel "4:72" 5]
def art4_72_lid5_vergoeding (g : Art4_41_Gebeurtenis) (reserve uitSubsidie totaal : Nat) : Nat :=
  match g with
  | .activiteitenBeeindigd | .subsidieIngetrokkenOfBeeindigd | .rechtspersoonOntbonden => reserve * uitSubsidie / totaal
  | .goederenVervreemdOfGewijzigd | .schadevergoedingOntvangen => 0

/-! ## Paragraaf 4.2.8.5: de subsidievaststelling -/

/-- Art. 4:73: er wordt per boekjaar vastgesteld, ook als voor meer jaren tegelijk is verleend. -/
@[artikel "4:73"]
def art4_73_aantalVaststellingen (v : Boekjaarverlening) : Nat := v.boekjaren

/-- Art. 4:74: de laatste dag voor de aanvraag tot vaststelling: zes maanden na het boekjaar, tenzij een wettelijk
voorschrift anders bepaalt. Bij een verlening voor meer boekjaren (art. 4:67 lid 2) hoeft de aanvraag niet: `none`. Drie
maanden of meer valt buiten de Algemene termijnenwet, dus de dag schuift niet op. -/
@[artikel "4:74"]
def art4_74_laatsteDag (v : Boekjaarverlening) (bijVoorschrift : Option Dag) (eindBoekjaar : Dag) : Option Dag :=
  if 2 ≤ v.boekjaren then none else some (bijVoorschrift.getD (maandenLater eindBoekjaar 6))

/-- Welk financieel stuk hoort bij de aanvraag tot vaststelling (art. 4:75). -/
@[artikel "4:75"]
inductive Art4_75_Stuk where
  | financieelVerslag
  /-- Lid 2: de jaarrekening van art. 2:361 BW. -/
  | jaarrekening
  deriving DecidableEq, Repr

@[artikel "4:75" 1, artikel "4:75" 2]
def art4_75_stuk (jaarrekeningVerplicht bijVerleningBepaald : Bool) : Art4_75_Stuk :=
  if jaarrekeningVerplicht || bijVerleningBepaald then .jaarrekening else .financieelVerslag

/-- Art. 4:75 lid 2 voor een ontvanger die alleen door titel 9 van Boek 2 BW een jaarrekening kan moeten maken: welk stuk hij inlevert, met de onderdelen van een
jaarrekening volgens art. 2:361 BW. -/
@[artikel "4:75" 2]
def art4_75_lid2_ontvanger (f : BurgerlijkWetboek.Ondernemingsfeiten) (r : BurgerlijkWetboek.Rechtsvorm) (bijVerlening exploitatieBeter : Bool) :
    Art4_75_Stuk × List BurgerlijkWetboek.Jaarrekeningstuk :=
  match art4_75_stuk (BurgerlijkWetboek.art2_360_titel9 f r) bijVerlening with
  | .jaarrekening => (.jaarrekening, BurgerlijkWetboek.art2_361_jaarrekening r exploitatieBeter false)
  | .financieelVerslag => (.financieelVerslag, [])

/-- **Een gewone stichting levert een financieel verslag in, een bv een jaarrekening.** Bij de verlening kan het bestuursorgaan ook van de stichting een jaarrekening
vragen. -/
theorem art4_75_stichting (e : Bool) : (art4_75_lid2_ontvanger {} .stichting false e).1 = .financieelVerslag ∧
    (art4_75_lid2_ontvanger {} .stichting true true) = (.jaarrekening, [.balans, .exploitatierekening, .toelichting]) ∧
    (art4_75_lid2_ontvanger {} .beslotenVennootschap false e) = (.jaarrekening, [.balans, .winstEnVerliesrekening, .toelichting]) := by cases e <;> decide

/-- Hoe afhankelijk de ontvanger van de subsidie is (art. 4:76 en 4:77). -/
@[artikel "4:76" 1, artikel "4:77"]
inductive Art4_76_Afhankelijkheid where
  | geheel | inOverwegendeMate | anders
  deriving DecidableEq, Repr

/-- Het financiële verslag volgens art. 4:76. -/
@[artikel "4:76"]
structure Art4_76_Verslag where
  /-- Lid 1: balans en exploitatierekening met toelichting. -/
  balansEnExploitatierekening : Bool
  /-- Lid 2: inzicht volgens aanvaardbare normen in vermogen en saldo en, voor zover mogelijk, solvabiliteit en
  liquiditeit. -/
  verantwoordInzicht : Bool
  /-- Lid 3: de balans is getrouw, duidelijk en stelselmatig. -/
  balansGetrouw : Bool
  /-- Lid 4: de exploitatierekening ook. -/
  exploitatierekeningGetrouw : Bool
  /-- Lid 5: sluit aan op de begroting en vergelijkt met het vorige jaar. -/
  aansluitingEnVergelijking : Bool
  deriving DecidableEq, Repr

/-- Art. 4:76 lid 1 en 4:77: gelden de eisen van art. 4:76? -/
@[artikel "4:76" 1, artikel "4:77"]
def art4_76_geldt (bepaald : Bool) : Art4_76_Afhankelijkheid → Bool
  | .geheel => true
  | .inOverwegendeMate => bepaald
  | .anders => false

@[artikel "4:76"]
def Art4_76_Verslag.voldoet (v : Art4_76_Verslag) : Bool :=
  v.balansEnExploitatierekening && v.verantwoordInzicht && v.balansGetrouw && v.exploitatierekeningGetrouw &&
    v.aansluitingEnVergelijking

/-- De controle door de accountant (art. 4:78 en 4:79). -/
@[artikel "4:78", artikel "4:79"]
structure Accountantscontrole where
  /-- Art. 4:78 lid 1 en 2: opdracht gegeven en onderzoek gedaan. -/
  onderzocht : Bool
  /-- Art. 4:78 lid 1: aan wie; hij moet accountant zijn als bedoeld in art. 2:393 lid 1 BW. -/
  accountant : BurgerlijkWetboek.Controleur
  /-- Art. 4:78 lid 3 en 4: verklaring over de getrouwheid, bij de aanvraag gevoegd. -/
  getrouwheidsverklaring : Bool
  /-- Art. 4:78 lid 5: vrijstelling of ontheffing. -/
  vrijgesteld : Bool := false
  /-- Art. 4:79 lid 1: bepaald is dat ook de naleving van verplichtingen wordt onderzocht. -/
  ookNaleving : Bool := false
  /-- Art. 4:79 lid 2: een aanwijzing over reikwijdte en intensiteit gaat mee. -/
  aanwijzing : Bool := false
  /-- Art. 4:79 lid 3: verklaring over de naleving. -/
  nalevingsverklaring : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:78 en 4:79: aan de controle is voldaan. De vrijstelling van art. 4:78 lid 5 noemt art. 4:79 niet; hier
vervalt met de opdracht van art. 4:78 lid 1 ook de uitbreiding ervan. -/
@[artikel "4:78", artikel "4:79" 1, artikel "4:79" 2, artikel "4:79" 3]
def Accountantscontrole.voldoet (c : Accountantscontrole) : Bool :=
  c.vrijgesteld || (c.onderzocht && c.accountant.bevoegd && c.getrouwheidsverklaring &&
    (!c.ookNaleving || (c.aanwijzing && c.nalevingsverklaring)))

/-- **Zonder echte accountant geen geldige controle**, hoe goed het onderzoek ook was. -/
theorem art4_78_boekhouder (c : Accountantscontrole) (h : c.accountant = .ander) (hv : c.vrijgesteld = false) : c.voldoet = false := by
  simp [Accountantscontrole.voldoet, h, hv, BurgerlijkWetboek.Controleur.bevoegd]

/-- Het activiteitenverslag (art. 4:80). -/
@[artikel "4:80"]
structure Art4_80_Activiteitenverslag where
  aardEnOmvang : Bool
  /-- Nagestreefde en gerealiseerde doelstellingen vergeleken. -/
  vergelijking : Bool
  toelichtingVerschillen : Bool
  deriving DecidableEq, Repr

@[artikel "4:80"]
def Art4_80_Activiteitenverslag.voldoet (v : Art4_80_Activiteitenverslag) : Bool :=
  v.aardEnOmvang && v.vergelijking && v.toelichtingVerschillen

/-- Art. 4:75–4:80: de aanvraag tot vaststelling is compleet. `financieelStukOk`: het stuk dat `art4_75_stuk` aanwijst,
is bijgevoegd. `eisen4_76`: de uitkomst van `art4_76_geldt`; art. 4:76 gaat alleen over het financiële verslag, niet
over een jaarrekening. -/
@[artikel "4:75" 1, artikel "4:76", artikel "4:78" 4, artikel "4:80"]
def art4_75_80_compleet (stuk : Art4_75_Stuk) (financieelStukOk eisen4_76 : Bool) (verslag : Option Art4_76_Verslag)
    (controle : Accountantscontrole) (activiteiten : Option Art4_80_Activiteitenverslag) : Bool :=
  financieelStukOk && activiteiten.any (·.voldoet) && controle.voldoet &&
    (stuk == .jaarrekening || !eisen4_76 || verslag.any (·.voldoet))

end Wetgeving.Awb
