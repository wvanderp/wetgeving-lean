import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Termijnen

/-!
# Awb, titel 9.2: klachtbehandeling door een ombudsman

Bron: BWBR0005537, toestand 2026-12-17. Art. 9:17–9:36a.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>
-/

namespace Wetgeving.Awb

/-! ## Afdeling 9.2.1: algemene bepalingen -/

/-- Art. 9:17: wie ombudsman is. -/
@[artikel "9:17"]
inductive Ombudsman where
  | nationaal
  /-- Een ombudsman of ombudscommissie van gemeente, provincie, waterschap of gemeenschappelijke regeling. -/
  | decentraal
  deriving DecidableEq, Repr

vereist WetNationaleOmbudsman voor Ombudsman omdat "onder a: de Nationale ombudsman en zijn bevoegdheid"
vereist Gemeentewet art "81p" voor Ombudsman omdat "onder b: de gemeentelijke ombudsman"
vereist Provinciewet art "79q" voor Ombudsman omdat "onder b: de provinciale ombudsman"
vereist Waterschapswet art "51b" voor Ombudsman omdat "onder b: de ombudsman van het waterschap"
vereist WetGemeenschappelijkeRegelingen voor Ombudsman omdat "onder b: de ombudsman van een gemeenschappelijke regeling"

/-- Art. 9:18 lid 2: een verzoekschrift bij de verkeerde ombudsman gaat met de ontvangstdatum door naar de bevoegde, en
de verzoeker hoort dat. -/
@[artikel "9:18" 2]
def art9_18_lid2_voldaan (onbevoegd doorgezonden ontvangstdatum verzoekerIngelicht : Bool) : Bool :=
  !onbevoegd || (doorgezonden && ontvangstdatum && verzoekerIngelicht)

/-- Wat de ombudsman doet als bezwaar, beroep of beklag openstaat (art. 9:19). -/
@[artikel "9:19" 1]
inductive Overdracht where
  /-- Het verzoekschrift gaat naar de bevoegde instantie. -/
  | aanInstantie
  /-- Terug naar de verzoeker, die dat wilde. -/
  | terugAanVerzoeker
  deriving DecidableEq, Repr

/-- Art. 9:19 lid 1. In beide gevallen wijst de ombudsman de verzoeker op de mogelijkheid. -/
@[artikel "9:19" 1]
def art9_19_overdracht (rechtsmiddelOpen wilTerug : Bool) : Option Overdracht :=
  if rechtsmiddelOpen then some (if wilTerug then .terugAanVerzoeker else .aanInstantie) else none

/-- Art. 9:19 lid 2 met 6:15 lid 3: de dag van ontvangst bij de ombudsman telt voor de termijn van bezwaar of beroep. -/
@[artikel "9:19" 2]
def art9_19_lid2_indieningsdag (bijOmbudsman bijInstantie : Dag) (kennelijkOnredelijk : Bool) : Dag :=
  art6_15_lid3_dagVanIndiening (some bijOmbudsman) kennelijkOnredelijk bijInstantie

/-- Art. 9:20: eerst een klacht bij het bestuursorgaan zelf, tenzij dat niet te vergen is of het verzoek juist over de
klachtbehandeling gaat. -/
@[artikel "9:20" 1, artikel "9:20" 2]
def art9_20_voldaan (klachtIngediend nietTeVergen overKlachtbehandeling : Bool) : Bool :=
  klachtIngediend || nietTeVergen || overKlachtbehandeling

/-- Art. 9:21: hoofdstuk 2 geldt overeenkomstig voor het verkeer met de ombudsman, behalve de doorzendplicht van art.
2:3 lid 1; daarvoor is er art. 9:18 lid 2. -/
@[artikel "9:21"]
def art9_21_geldt (art2_3_lid1 : Bool) : Bool := !art2_3_lid1

/-! ## Afdeling 9.2.2: bevoegdheid -/

/-- Wat over de gedraging en de procedures bekend is (art. 9:22). -/
@[artikel "9:22"]
structure Onbevoegdheidsfeiten where
  /-- a: algemeen regeringsbeleid of algemeen beleid van het bestuursorgaan. -/
  algemeenBeleid : Bool := false
  /-- b: een algemeen verbindend voorschrift. -/
  voorschrift : Bool := false
  /-- c: beklag of beroep staat open. -/
  beklagOfBeroepOpen : Bool := false
  /-- c: de gedraging is het niet tijdig nemen van een besluit. -/
  nietTijdigBesluit : Bool := false
  /-- c: een beklag- of beroepsprocedure loopt. -/
  beklagOfBeroepLoopt : Bool := false
  /-- d: een bestuursrechter deed uitspraak. -/
  uitspraakBestuursrechter : Bool := false
  /-- e: bij een andere rechter loopt een procedure, of staat beroep open tegen zijn uitspraak. -/
  andereRechterLoopt : Bool := false
  /-- f: de rechterlijke macht houdt toezicht op de gedraging. -/
  toezichtRechterlijkeMacht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 9:22: de ombudsman is bevoegd, ook om een onderzoek voort te zetten. -/
@[artikel "9:22"]
def Onbevoegdheidsfeiten.bevoegd (f : Onbevoegdheidsfeiten) : Bool :=
  !(f.algemeenBeleid || f.voorschrift || (f.beklagOfBeroepOpen && !f.nietTijdigBesluit) || f.beklagOfBeroepLoopt ||
    f.uitspraakBestuursrechter || f.andereRechterLoopt || f.toezichtRechterlijkeMacht)

/-- Zodra er beroep loopt tegen het niet tijdig beslissen, is de ombudsman niet meer bevoegd. -/
example : ({ beklagOfBeroepOpen := true, nietTijdigBesluit := true } : Onbevoegdheidsfeiten).bevoegd = true ∧
    ({ nietTijdigBesluit := true, beklagOfBeroepLoopt := true } : Onbevoegdheidsfeiten).bevoegd = false := by decide

/-- Gronden waarop een onderzoek niet hoeft (art. 9:23). -/
@[artikel "9:23"]
inductive GeenPlicht where
  | verzoekschriftVoldoetNiet                       -- a, art. 9:28 lid 1 en 2
  | kennelijkOngegrond                              -- b
  | kennelijkOnvoldoendeBelang                      -- c
  | verzoekerIsAnder                                -- d
  /-- e: bezwaar staat open. `nietTijdig`: het gaat om niet tijdig beslissen. -/
  | bezwaarOpen (nietTijdig : Bool)
  | bezwaarLoopt                                    -- e, slot
  | rechtsmiddelHadGekund                           -- f
  | uitspraakAndereRechter                          -- g
  | eerstKlachtOntbreekt                            -- h, art. 9:20 lid 1
  /-- i: hetzelfde verzoek is in behandeling of afgedaan. `nieuwFeit`: na afdoening kwam iets nieuws aan het licht dat
  tot een ander oordeel had kunnen leiden. -/
  | herhaling (inBehandeling nieuwFeit : Bool)
  | samenhangendeProcedure                          -- j
  | samenhangAndereRechter                          -- k
  | alsnogTegemoetgekomen                           -- l
  | onafhankelijkeKlachtinstantie                   -- m
  deriving DecidableEq, Repr

/-- Art. 9:23: deze omstandigheid neemt de plicht weg. -/
@[artikel "9:23"]
def GeenPlicht.geldt : GeenPlicht → Bool
  | .bezwaarOpen nietTijdig => !nietTijdig
  | .herhaling inBehandeling nieuwFeit => inBehandeling || !nieuwFeit
  | _ => true

/-- De dagen die de termijn voor een verzoek bepalen (art. 9:24). -/
@[artikel "9:24"]
structure Verzoektermijn where
  /-- Lid 1 onder a en b: de dag van de kennisgeving, of waarop de klachtbehandeling anders eindigde of had moeten
  eindigen. -/
  klachtbehandelingGeeindigd : Option Dag
  /-- Lid 2: eerst klagen was redelijkerwijs niet te vergen. -/
  klachtNietTeVergen : Bool := false
  gedraging : Dag
  /-- Lid 2, tweede zin: binnen een jaar kwam er een andere procedure, en die eindigde op deze dag. -/
  procedureGeeindigd : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 9:24: de laatste dag waarop een verzoek de ombudsman nog verplicht: een jaar na het begin van de termijn.
`none` zolang er geen begin is. -/
@[artikel "9:24" 1, artikel "9:24" 2]
def Verzoektermijn.laatsteDag (t : Verzoektermijn) : Option Dag :=
  let begin_ := if t.klachtNietTeVergen then some (t.procedureGeeindigd.getD t.gedraging)
    else t.klachtbehandelingGeeindigd
  begin_.map (Kalender.jarenLater · 1)

/-- Art. 9:24: het verzoek is te laat, dus onderzoek hoeft niet meer. -/
@[artikel "9:24" 1, artikel "9:24" 2]
def Verzoektermijn.teLaat (t : Verzoektermijn) (ingediend : Dag) : Bool :=
  t.laatsteDag.any fun d => decide (d < ingediend)

/-- Wat de ombudsman met een verzoek moet doen. -/
@[artikel "9:18" 3]
inductive Onderzoeksplicht where
  /-- Art. 9:18 lid 3: onderzoeken. -/
  | verplicht
  /-- Art. 9:23 en 9:24: het mag, maar hoeft niet. -/
  | vrij
  /-- Art. 9:22: het mag niet. -/
  | onbevoegd
  deriving DecidableEq, Repr

/-- Art. 9:18 lid 1 en 3 met 9:22–9:24. -/
@[artikel "9:18" 1, artikel "9:18" 3, artikel "9:22", artikel "9:23", artikel "9:24"]
def onderzoeksplicht (f : Onbevoegdheidsfeiten) (g : List GeenPlicht) (t : Verzoektermijn) (ingediend : Dag) :
    Onderzoeksplicht :=
  if !f.bevoegd then .onbevoegd else if g.any (·.geldt) || t.teLaat ingediend then .vrij else .verplicht

/-- Art. 9:25: stopt de ombudsman, of begint hij niet, dan hoort de verzoeker schriftelijk waarom. Liep het onderzoek
al, dan horen ook het bestuursorgaan en degene over wie het ging het. -/
@[artikel "9:25" 1, artikel "9:25" 2]
def art9_25_voldaan (liepAl verzoeker bestuursorgaan beklaagde redenen : Bool) : Bool :=
  verzoeker && redenen && (!liepAl || (bestuursorgaan && beklaagde))

/-- Art. 9:26: ook zonder verzoek kan de ombudsman onderzoek doen, behalve in de gevallen van art. 9:22. -/
@[artikel "9:26"]
def art9_26_eigenBeweging (f : Onbevoegdheidsfeiten) : Bool := f.bevoegd

/-- Art. 9:27 lid 1 en 2: het oordeel. De maatstaf is behoorlijkheid, niet rechtmatigheid. Deed een rechter uitspraak,
dan neemt de ombudsman diens rechtsgronden in acht. -/
@[artikel "9:27" 1, artikel "9:27" 2]
def art9_27_oordeelInOrde (beoordeeldOpBehoorlijkheid rechterlijkeUitspraak rechtsgrondenInAcht : Bool) : Bool :=
  beoordeeldOpBehoorlijkheid && (!rechterlijkeUitspraak || rechtsgrondenInAcht)

/-- Art. 9:27 lid 3 en 9:36 lid 4: een aanbeveling bindt het bestuursorgaan niet. Het moet binnen een redelijke termijn
antwoorden, en motiveren als het haar niet wil volgen. -/
@[artikel "9:27" 3, artikel "9:36" 4]
def aanbevelingBeantwoord (gedaan binnenRedelijkeTermijn volgtOp gemotiveerd : Bool) : Bool :=
  !gedaan || (binnenRedelijkeTermijn && (volgtOp || gemotiveerd))

/-! ## Afdeling 9.2.3: procedure -/

/-- Het verzoekschrift aan de ombudsman (art. 9:28). -/
@[artikel "9:28"]
structure Ombudsverzoekschrift where
  ondertekend : Bool
  naamEnAdres : Bool         -- a
  dagtekening : Bool         -- b
  /-- c: de gedraging, wie zich zo gedroeg en jegens wie, als dat niet de verzoeker is. -/
  gedraging : Bool
  gronden : Bool             -- d
  /-- e: hoe de klacht bij het bestuursorgaan is ingediend, en zo mogelijk de uitkomst. -/
  eerdereKlacht : Bool
  /-- Lid 2. -/
  vertalingNodig : Bool := false
  vertaling : Bool := false
  deriving DecidableEq, Repr

@[artikel "9:28" 1, artikel "9:28" 2]
def Ombudsverzoekschrift.voldoet (v : Ombudsverzoekschrift) : Bool :=
  v.ondertekend && v.naamEnAdres && v.dagtekening && v.gedraging && v.gronden && v.eerdereKlacht &&
    (!v.vertalingNodig || v.vertaling)

/-- Art. 9:28 lid 3: bij een gebrek, of een weigering op grond van art. 2:15, krijgt de verzoeker eerst een termijn voor
herstel. Pas daarna kan de ombudsman art. 9:23 onder a gebruiken. -/
@[artikel "9:28" 3]
def art9_28_lid3_magAfzien (gebrekOfGeweigerd hersteltermijnGeboden hersteld : Bool) : Bool :=
  gebrekOfGeweigerd && hersteltermijnGeboden && !hersteld

/-- Art. 9:29: wie bij de gedraging was betrokken, werkt niet mee. Art. 9:7 lid 2 heeft een uitzondering; hier is er
geen.
-/
@[artikel "9:29"]
def art9_29_magMeewerken (betrokkenBijGedraging : Bool) : Bool := !betrokkenBijGedraging

/-- Art. 9:30: bestuursorgaan, beklaagde en verzoeker kunnen hun standpunt toelichten. De ombudsman beslist of dat
schriftelijk of mondeling gaat en of zij elkaar daarbij treffen. -/
@[artikel "9:30" 1, artikel "9:30" 2]
def art9_30_voldaan (bestuursorgaan beklaagde verzoeker : Bool) : Bool := bestuursorgaan && beklaagde && verzoeker

/-- Van wie de ombudsman inlichtingen of stukken vraagt (art. 9:31). -/
@[artikel "9:31" 1, artikel "9:31" 3]
inductive OmbudsBevraagde where
  | bestuursorgaan
  /-- Iemand die onder zijn verantwoordelijkheid werkt, of heeft gewerkt. -/
  | medewerker
  | getuige
  | verzoeker
  /-- Ieder ander die stukken heeft. -/
  | ander
  deriving DecidableEq, Repr

inductive OmbudsVraag where
  | inlichtingen
  /-- Schriftelijk gevraagde stukken, binnen een termijn. -/
  | stukken
  deriving DecidableEq, Repr

/-- Een weigering of beperking (art. 9:31 lid 4–6). -/
@[artikel "9:31" 4, artikel "9:31" 5, artikel "9:31" 6]
structure OmbudsWeigering where
  gewichtigeRedenen : Bool
  /-- Lid 5: de ombudsman vindt de weigering gerechtvaardigd. -/
  gerechtvaardigdBevonden : Bool
  deriving DecidableEq, Repr

/-- Art. 9:31 lid 1–6: moet de bevraagde voldoen? Inlichtingen over beleid lopen via de minister of het bestuursorgaan
(lid 2). Een ander hoeft alleen stukken te geven. -/
@[artikel "9:31" 1, artikel "9:31" 2, artikel "9:31" 3, artikel "9:31" 4, artikel "9:31" 5, artikel "9:31" 6]
def OmbudsBevraagde.moetVoldoen (v : OmbudsVraag) (overBeleid viaOrgaan : Bool) (w : Option OmbudsWeigering)
    (b : OmbudsBevraagde) : Bool :=
  (b != .ander || v == .stukken) && (!(v == .inlichtingen && overBeleid) || viaOrgaan) &&
    !(w.any fun x => x.gewichtigeRedenen && x.gerechtvaardigdBevonden)

/-- Art. 9:31 lid 1: bij een college kiest het college wie komt, tenzij de ombudsman leden aanwijst. -/
@[artikel "9:31" 1]
def art9_31_wieVerschijnt {L : Type} (doorCollege : List L) (aangewezen : List L) : List L :=
  if aangewezen.isEmpty then doorCollege else aangewezen

/-- Art. 9:32: opgeroepen deskundigen en tolken verschijnen en zijn onpartijdig. Bepaalt de ombudsman dat getuigen of
tolken eerst eed of belofte afleggen, dan kunnen zij pas daarna aan de slag. Deskundigen vallen daar niet onder. -/
@[artikel "9:32" 1, artikel "9:32" 2, artikel "9:32" 3]
def art9_32_magOptreden (deskundige onpartijdig eedBepaald afgelegd : Bool) : Bool :=
  onpartijdig && (deskundige || !eedBepaald || afgelegd)

/-- Wie de vergoeding aan opgeroepen personen betaalt (art. 9:33). -/
@[artikel "9:33"]
inductive OmbudsVergoeding where
  /-- De gemeente, provincie, het waterschap of de gemeenschappelijke regeling. -/
  | decentraleRechtspersoon
  | rijk
  | geen
  deriving DecidableEq, Repr

/-- Art. 9:33 lid 1 en 2. Wie in openbare dienst is en in verband met die taak werd opgeroepen, krijgt niets. -/
@[artikel "9:33" 1, artikel "9:33" 2]
def art9_33_vergoeding (orgaanVanDecentraleRechtspersoon opgeroepenAlsAmbtenaar : Bool) : OmbudsVergoeding :=
  if opgeroepenAlsAmbtenaar then .geen
  else if orgaanVanDecentraleRechtspersoon then .decentraleRechtspersoon else .rijk

vereist WetTarievenInStrafzaken voor art9_33_vergoeding omdat "lid 1: de hoogte van de vergoeding"

/-- Art. 9:34 lid 1: toegang voor een onderzoek ter plaatse. Een woning alleen met toestemming; anders dan de griffier
bij de bestuursrechter (art. 8:51) heeft de ombudsman geen machtiging tot binnentreden. -/
@[artikel "9:34" 1]
def art9_34_toegang (redelijkerwijsNodig woning toestemmingBewoner : Bool) : Bool :=
  redelijkerwijsNodig && (!woning || toestemmingBewoner)

/-- Art. 9:34 lid 2 en 3: bestuursorganen werken mee en er is een proces-verbaal. -/
@[artikel "9:34" 2, artikel "9:34" 3]
def art9_34_uitgevoerd (medewerkingVereist medewerking procesVerbaal : Bool) : Bool :=
  (!medewerkingVereist || medewerking) && procesVerbaal

/-- Art. 9:35: vóór het einde krijgen bestuursorgaan, beklaagde en verzoeker de bevindingen schriftelijk, met een
termijn om te reageren. -/
@[artikel "9:35" 1, artikel "9:35" 2]
def art9_35_voldaan (bestuursorgaan beklaagde verzoeker gelegenheidReactie : Bool) : Bool :=
  bestuursorgaan && beklaagde && verzoeker && gelegenheidReactie

/-- Het rapport van de ombudsman (art. 9:36 lid 1–3). -/
@[artikel "9:36" 1, artikel "9:36" 2, artikel "9:36" 3]
structure Ombudsrapport where
  bevindingenEnOordeel : Bool
  /-- Lid 1: geen informatie die volgens art. 5.1 Wet open overheid niet openbaar mag worden. -/
  uitzonderingenWooInAcht : Bool
  behoorlijk : Bool
  /-- Lid 2: bij onbehoorlijk gedrag het geschonden vereiste. -/
  vereisteVermeld : Bool := false
  /-- Lid 3: gezonden aan bestuursorgaan, verzoeker en beklaagde. -/
  gezonden : Bool
  deriving DecidableEq, Repr

vereist WetOpenOverheid art "5.1" voor Ombudsrapport omdat "lid 1: wat niet openbaar mag worden"

@[artikel "9:36" 1, artikel "9:36" 2, artikel "9:36" 3]
def Ombudsrapport.inOrde (r : Ombudsrapport) : Bool :=
  r.bevindingenEnOordeel && r.uitzonderingenWooInAcht && (r.behoorlijk || r.vereisteVermeld) && r.gezonden

/-- Hoe een onderzoek van de ombudsman begon (art. 9:36a). -/
@[artikel "9:36a" 1, artikel "9:36a" 2]
inductive Ombudsonderzoek where
  /-- Art. 9:18: op verzoek. -/
  | opVerzoek
  /-- Art. 9:26: uit eigen beweging. -/
  | eigenBeweging
  deriving DecidableEq, Repr

/-- Art. 9:36a lid 1: wat de ombudsman over een onderzoek heeft maar niet in het rapport opnam, is niet openbaar. Dat geldt voor
beide soorten onderzoek. -/
@[artikel "9:36a" 1]
def art9_36a_lid1_openbaar (_o : Ombudsonderzoek) (inRapport : Bool) : Bool := inRapport

/-- Art. 9:36a lid 2: een Woo-verzoek aan de ombudsman om informatie die een bestuursorgaan voor het onderzoek gaf, gaat door
naar dat bestuursorgaan. -/
@[artikel "9:36a" 2]
def art9_36a_doorzenden (_o : Ombudsonderzoek) (doorBestuursorgaanVerstrektVoorOnderzoek : Bool) : Bool :=
  doorBestuursorgaanVerstrektVoorOnderzoek

/-- **Wie stukken uit een onderzoek zoekt, moet bij het bestuursorgaan zijn.** De ombudsman geeft ze niet zelf vrij, maar zendt het
verzoek door, ook als hij het onderzoek uit eigen beweging begon. -/
theorem art9_36a_viaBestuursorgaan (o : Ombudsonderzoek) :
    art9_36a_lid1_openbaar o false = false ∧ art9_36a_doorzenden o true = true := ⟨rfl, rfl⟩

vereist WetOpenOverheid art "4.1" voor art9_36a_doorzenden omdat "het verzoek om openbaarmaking"

end Wetgeving.Awb
