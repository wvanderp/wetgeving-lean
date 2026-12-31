import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvStemmen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Openbaarmaking
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Pauliana

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 5: het bestuur (art. 2:129–2:134 en 2:136–2:139)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

De verdeling tussen uitvoerende en niet uitvoerende bestuurders (art. 2:129a) staat in `Boek2/Bestuurstaken.lean`, het standpunt van de ondernemingsraad (art. 2:134a) in `Boek2/NvVergadering.lean` en de bezoldiging in
`Boek2/NvBezoldiging.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Besturen (art. 2:129) -/

/-- Een beperking van het bestuur in de statuten. -/
@[artikel "2:129" 1, artikel "2:129" 3, artikel "2:129" 4]
inductive Bestuursbeperking where
  /-- Lid 3: een besluit heeft goedkeuring nodig. -/
  | goedkeuringVan (o : Vennootschapsorgaan)
  /-- Lid 4: aanwijzingen. `algemeneLijnen`: over de algemene lijnen van het beleid, op terreinen die de statuten noemen. -/
  | aanwijzingenVan (o : Vennootschapsorgaan) (algemeneLijnen : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:129 lid 3 en 4: de beperking kan in de statuten staan. -/
@[artikel "2:129" 3, artikel "2:129" 4]
def Bestuursbeperking.toegestaan : Bestuursbeperking → Bool
  | .goedkeuringVan o => o.orgaan
  | .aanwijzingenVan o a => o.orgaan && a

/-- Art. 2:129 lid 1: het bestuur bepaalt in ieder geval beleid en strategie: bij een nv die in ruime zin is genoteerd. Bij een andere nv kunnen de statuten daarvan afwijken. -/
@[artikel "2:129" 1]
def art2_129_strategieBijBestuur (n : Notering) (statutenAnders : Bool) : Bool := n.ruim || !statutenAnders

/-- Waarnaar een bestuurder of commissaris zich richt. -/
@[artikel "2:129" 5, artikel "2:140" 2]
inductive Richtsnoer where
  | vennootschapEnOnderneming
  | aandeelhouder
  | werknemers
  deriving DecidableEq, Repr

/-- Art. 2:129 lid 5 en 2:140 lid 2, en bij de vereniging art. 2:44 lid 3 en 2:47 lid 2: een besluit is genomen naar het juiste richtsnoer: het belang van de vennootschap en haar onderneming, niet dat van één groep. -/
@[artikel "2:44" 3, artikel "2:47" 2, artikel "2:129" 5, artikel "2:140" 2]
def richtsnoerGevolgd (gevolgd : Richtsnoer) : Bool := gevolgd == .vennootschapEnOnderneming

/-- Art. 2:129 lid 2 en 2:140 lid 4: deze bestuurder of commissaris kan zoveel stemmen hebben: meer dan één alleen als de statuten hem met naam of functie noemen, en dan niet meer dan de anderen samen. Eén stem heeft ieder, ook wie het enige lid is (leeskeuze, zie `art2_44_en_47_stemmen`). -/
@[artikel "2:129" 2, artikel "2:140" 4]
def meervoudigStemrecht (stemmen stemmenAnderen : Nat) (inStatutenAangeduid : Bool) : Bool := art2_44_en_47_stemmen stemmen stemmenAnderen inStatutenAangeduid

/-- Art. 2:129 lid 6 en 2:140 lid 5: wie besluit. Leden met een tegenstrijdig belang doen niet mee. "Wanneer hierdoor
geen" besluit kan worden genomen, gaat het van het bestuur naar de raad van commissarissen, en van de raad of zonder
raad naar de algemene vergadering, tenzij de statuten iets anders zeggen. `minimum`: zoveel leden moeten volgens de
statuten ten minste meedoen. Waren er zonder het tegenstrijdige belang ook al te weinig, dan komt het niet "hierdoor" en
schuift er niets door. Zo ook bij de vereniging (art. 2:44 lid 6 en 2:47 lid 7). -/
@[artikel "2:129" 6, artikel "2:140" 5]
def beslisserBijBelang (bestuursbesluit : Bool) (leden : List Orgaanlid) (raadAanwezig statutenAnders : Bool)
    (minimum : Nat := 1) : OrgaanVereniging :=
  let nodig := max 1 minimum
  if nodig ≤ leden.length ∧ (leden.filter (·.doetMee)).length < nodig then
    art2_44_en_47_beslisser bestuursbesluit (leden.filter (!·.doetMee)) raadAanwezig statutenAnders
  else if bestuursbesluit then .bestuur else .raadVanCommissarissen

/-- **Een bestuurder beslist niet mee over de verkoop van een pand van de nv aan hemzelf.** Is er nog een ander, dan
beslist die alleen; zijn zij allebei betrokken, dan de commissarissen, en zonder commissarissen de aandeelhouders. -/
theorem art2_129_eigenPand (r s : Bool) : beslisserBijBelang true [⟨true⟩, ⟨false⟩] r s = .bestuur ∧ beslisserBijBelang true [⟨true⟩, ⟨true⟩] true s = .raadVanCommissarissen ∧ beslisserBijBelang true [⟨true⟩] false false = .algemeneVergadering ∧
    beslisserBijBelang true [⟨true⟩] false true = .statutairAangewezen ∧ beslisserBijBelang false [⟨true⟩] true false = .algemeneVergadering ∧ beslisserBijBelang false [⟨false⟩] true false = .raadVanCommissarissen := by cases r <;> cases s <;> decide

/-- **Eisen de statuten dat er twee bestuurders meebeslissen, dan is één overgebleven bestuurder te weinig.** Het
besluit gaat dan naar de commissarissen. Een bestuur dat al te klein was of leeg is, schuift zijn werk zo niet door. -/
theorem art2_129_teWeinigOver (s : Bool) :
    beslisserBijBelang true [⟨true⟩, ⟨false⟩] true s 2 = .raadVanCommissarissen ∧
    beslisserBijBelang true [⟨true⟩, ⟨false⟩] false false 2 = .algemeneVergadering ∧
    beslisserBijBelang true [⟨true⟩, ⟨false⟩, ⟨false⟩] true s 2 = .bestuur ∧
    beslisserBijBelang true [⟨false⟩] true s 2 = .bestuur ∧ beslisserBijBelang true [] true s = .bestuur ∧
    beslisserBijBelang false [⟨true⟩, ⟨false⟩] true false 2 = .algemeneVergadering := by cases s <;> decide

/-- **De bank kan geen veto over bestuursbesluiten krijgen via de statuten, de commissarissen wel.** Aanwijzingen gaan over de grote lijn, niet over één contract. Een voorzitter kan twee stemmen hebben, maar niet als er maar één ander is. -/
theorem art2_129_veto : (Bestuursbeperking.goedkeuringVan .buitenstaander).toegestaan = false ∧ (Bestuursbeperking.goedkeuringVan .raadVanCommissarissen).toegestaan = true ∧ (Bestuursbeperking.aanwijzingenVan .algemeneVergadering false).toegestaan = false ∧
    (Bestuursbeperking.aanwijzingenVan .algemeneVergadering true).toegestaan = true ∧ (Bestuursbeperking.aanwijzingenVan .buitenstaander true).toegestaan = false ∧ meervoudigStemrecht 2 2 true = true ∧ meervoudigStemrecht 2 1 true = false ∧ meervoudigStemrecht 1 0 false = true ∧ meervoudigStemrecht 2 2 false = false ∧
    art2_129_strategieBijBestuur .vergelijkbaarBuitenEU true = true ∧ art2_129_strategieBijBestuur .geen true = false ∧ art2_129_strategieBijBestuur .geen false = true ∧
    richtsnoerGevolgd .aandeelhouder = false ∧ richtsnoerGevolgd .werknemers = false ∧ richtsnoerGevolgd .vennootschapEnOnderneming = true := by decide

/-! ## Vertegenwoordigen (art. 2:130) -/

/-- **Een procuratiehouder met een limiet van € 10.000 bindt de nv niet voor een ton, als die limiet in het handelsregister staat**; de directeur wel. Staat de limiet er niet, dan is een onkundige
wederpartij beschermd (art. 2:6 lid 2, tweede zin). -/
theorem art2_6_lid2_procuratiehouder (d : Dag) : let p := Ondertekenaar.anderVolgensStatuten true
    p.bindt .bedragsgrens true false (some d) d = false ∧ p.bindt .bedragsgrens true false none d = true ∧ p.bindt .bedragsgrens true false (some (d + 1)) d = true ∧
    p.bindt .bedragsgrens true true none d = false ∧ p.bindt .bedragsgrens false true (some d) d = true ∧ p.bindt (.samenMetAnder false) true false (some d) d = false ∧
    p.bindt (.samenMetAnder true) true false (some d) d = true ∧ Ondertekenaar.bestuurder.bindt .bedragsgrens true false (some d) d = true := by simp [Ondertekenaar.bindt, art2_6_tegenwerpelijk]

/-- **Een bestuurder die intern maar tot € 10.000 mag tekenen, bindt de nv ook voor een ton**, zelfs als de wederpartij het wist. Een tweehandtekeningenclausule werkt wel, als zij in het handelsregister staat. De wederpartij zelf kan zich er nooit op beroepen. -/
theorem art2_130_tekenen (d : Dag) : Ondertekenaar.bestuurder.bindt .bedragsgrens true true (some d) d = true ∧ Ondertekenaar.bestuurder.bindt (.samenMetAnder false) true false (some d) d = false ∧ Ondertekenaar.bestuurder.bindt (.samenMetAnder false) true false none d = true ∧
    Ondertekenaar.bestuurder.bindt (.samenMetAnder false) true true none d = false ∧ Ondertekenaar.bestuurder.bindt (.samenMetAnder false) false true (some d) d = true ∧ Ondertekenaar.bestuurder.bindt (.samenMetAnder true) true true (some d) d = true ∧
    Ondertekenaar.bestuurder.bindt .bestuurderUitgesloten true false (some d) d = false ∧ Ondertekenaar.helBestuur.bindt .bestuurderUitgesloten true true (some d) d = true ∧ (Ondertekenaar.anderVolgensStatuten false).bindt .geen false false none d = false ∧
    (Ondertekenaar.anderVolgensStatuten true).bindt .geen true true none d = true ∧ Ondertekenaar.bestuurder.bindt .geen true true (some d) d = true := by simp [Ondertekenaar.bindt, art2_6_tegenwerpelijk]

/-- Art. 2:130 lid 1 en 3, "voor zover uit de wet niet anders voortvloeit": is de nv gebonden, als ook de wet zelf een
voorwaarde aan de vertegenwoordiging stelt? `wettelijkVereisteOntbreekt`: daaraan is niet voldaan, zoals bij de
goedkeuring van art. 2:94 lid 2. Ook "een wettelijk … voorgeschreven beperking" kan alleen de nv inroepen. De
wederpartij kan zich niet op onkunde beroepen: art. 2:6 lid 2 gaat alleen over statutaire onbevoegdheid. -/
@[artikel "2:130" 1, artikel "2:130" 3]
def Ondertekenaar.bindtBinnenWet (o : Ondertekenaar) (wettelijkVereisteOntbreekt : Bool) (b : Tekenbeperking)
    (vennootschapRoeptIn wederpartijWist : Bool) (gepubliceerd : Option Dag) (d : Dag) : Bool :=
  o.bindt b vennootschapRoeptIn wederpartijWist gepubliceerd d && !(wettelijkVereisteOntbreekt && vennootschapRoeptIn)

/-- Een zaak tussen de nv en haar bestuurder. -/
@[artikel "2:131"]
inductive Bestuurderszaak where
  /-- Een vordering over de overeenkomst, ook die van art. 2:138. `bedrag`: in eurocent; `none`: onbepaald. -/
  | vordering (bedrag : Option Nat)
  /-- Een verzoek tot ontbinding van de arbeidsovereenkomst (art. 7:671b en 7:671c). -/
  | ontbindingsverzoek
  deriving DecidableEq, Repr

/-- Art. 2:131: de zaak hoort bij de rechtbank en niet bij de kantonrechter: bij een onbepaald bedrag, bij meer dan €
25.000 en bij een ontbindingsverzoek. -/
@[artikel "2:131"]
def Bestuurderszaak.bijRechtbank : Bestuurderszaak → Bool
  | .vordering b => b.all (2500000 < ·)
  | .ontbindingsverzoek => true

/-- Art. 2:131: deze rechter kan de zaak op grond van dit artikel behandelen: "De rechtbank, binnen welker rechtsgebied
de vennootschap haar woonplaats heeft", en niet de kantonrechter. Rechtbanken en rechtsgebieden hebben een nummer. -/
@[artikel "2:131"]
def Bestuurderszaak.bevoegdeRechter (z : Bestuurderszaak) (rechtbank rechtsgebiedNv : Nat) (kantonrechter : Bool) : Bool :=
  z.bijRechtbank && rechtbank == rechtsgebiedNv && !kantonrechter

/-- **Een bestuurder procedeert waar de nv zit, niet waar hij woont.** Ook daar gaat hij niet naar de kantonrechter. -/
theorem art2_131_waar : Bestuurderszaak.ontbindingsverzoek.bevoegdeRechter 1 1 false = true ∧
    Bestuurderszaak.ontbindingsverzoek.bevoegdeRechter 2 1 false = false ∧
    Bestuurderszaak.ontbindingsverzoek.bevoegdeRechter 1 1 true = false ∧
    (Bestuurderszaak.vordering (some 2500000)).bevoegdeRechter 1 1 false = false := by decide

/-- **Een ontslagen bestuurder gaat niet naar de kantonrechter**, ook niet voor zijn arbeidscontract. Alleen een kleine vordering tot en met € 25.000 valt buiten de regel. -/
theorem art2_131_kanton : (Bestuurderszaak.vordering (some 2500000)).bijRechtbank = false ∧ (Bestuurderszaak.vordering (some 2500001)).bijRechtbank = true ∧ (Bestuurderszaak.vordering none).bijRechtbank = true ∧ Bestuurderszaak.ontbindingsverzoek.bijRechtbank = true := by decide

/-! ## Benoemen, schorsen en ontslaan (art. 2:132–2:134) -/

/-- Art. 2:132 lid 1, 2:142 lid 1 en 2:162: wie een bestuurder benoemt. `none`: bij de oprichting, in de akte. -/
@[artikel "2:132" 1]
def art2_132_benoemer (bijOprichting structuurregimeMetArt162 : Bool) : Option Vennootschapsorgaan := if bijOprichting then none else if structuurregimeMetArt162 then some .raadVanCommissarissen else some .algemeneVergadering

/-- Art. 2:132 lid 1, tweede en derde zin: het benoemingsbesluit is volledig: bij verdeelde taken zegt de algemene
vergadering of iemand uitvoerend of niet uitvoerend wordt. Dat geldt niet als de raad van commissarissen volgens art.
2:162 benoemt. -/
@[artikel "2:132" 1]
def art2_132_soortBepaald (benoemer : Option Vennootschapsorgaan) (takenVerdeeld : Bool) (uitvoerend : Option Bool) : Bool :=
  benoemer == some .raadVanCommissarissen || !takenVerdeeld || uitvoerend.isSome

/-- Art. 2:132 lid 2 en 2:142 lid 1: de kandidaat is benoembaar: hij voldoet aan de eisen uit de statuten, of de vergadering zet ze opzij met twee derde van de stemmen die meer dan de helft van het kapitaal vertegenwoordigen. -/
@[artikel "2:132" 2, artikel "2:142" 1]
def voldoetAanKwaliteitseis (voldoet : Bool) (terzijde : Stemming) : Bool := voldoet || terzijde.doorbreekt

/-- Art. 2:132 lid 3: de bestuurder heeft een arbeidsovereenkomst: nooit bij een nv die in ruime zin is genoteerd. `kenmerken`: aan art. 7:610 is voldaan. -/
@[artikel "2:132" 3]
def art2_132_arbeidsovereenkomst (kenmerken : Bool) (n : Notering) : Bool := kenmerken && !n.ruim

/-- Art. 2:133 lid 1–3: de benoeming uit een voordracht. Uitkomst voor de kandidaat van de voordracht: benoemd of niet.
`besluit`: de stemming over de voordracht. Bij één kandidaat is elk besluit een benoeming, tenzij de vergadering het
bindende karakter wegneemt. Zonder uitgebrachte stemmen is er geen "besluit over de voordracht". -/
@[artikel "2:133" 1, artikel "2:133" 2, artikel "2:133" 3]
def art2_133_benoemd (bindendInStatuten : Bool) (kandidatenPerPlaats : Nat) (besluit doorbreking : Stemming) : Bool :=
  if bindendInStatuten && !doorbreking.doorbreekt then (kandidatenPerPlaats == 1 && decide (0 < besluit.uitgebracht)) || besluit.volstrekt else besluit.volstrekt

/-- Art. 2:133 lid 4: bij benoeming door de raad van commissarissen gelden de regels over een bindende voordracht niet; art. 2:162 verbiedt haar dan. -/
@[artikel "2:133" 4]
def art2_133_lid4_voordrachtsregels (benoemer : Option Vennootschapsorgaan) : Bool := benoemer == some .algemeneVergadering

/-- **Staat er één naam op de lijst, dan is die persoon gekozen, ook als de helft tegen is**, behalve als twee derde van de stemmen met meer dan de helft van het kapitaal de lijst opzij zet. -/
theorem art2_133_eenNaam : let tegen : Stemming := { voor := 1, uitgebracht := 10, geplaatst := 100 }; let weg : Stemming := { voor := 2, uitgebracht := 3, kapitaalVoor := 51, geplaatst := 100 }
    art2_133_benoemd true 1 tegen tegen = true ∧ art2_133_benoemd true 1 { voor := 0, uitgebracht := 0 } tegen = false ∧ art2_133_benoemd true 1 { voor := 0, uitgebracht := 1 } tegen = true ∧
    art2_133_benoemd true 1 tegen weg = false ∧ art2_133_benoemd true 2 tegen tegen = false ∧
    art2_133_benoemd true 1 tegen { weg with kapitaalVoor := 50 } = true ∧
    art2_133_benoemd false 1 tegen tegen = false ∧
    art2_133_benoemd true 2 { tegen with voor := 6 } tegen = true ∧ voldoetAanKwaliteitseis false weg = true ∧ voldoetAanKwaliteitseis false tegen = false ∧ voldoetAanKwaliteitseis true tegen = true ∧
    art2_133_lid4_voordrachtsregels (art2_132_benoemer false true) = false ∧
    art2_133_lid4_voordrachtsregels (art2_132_benoemer false false) = true ∧ art2_132_benoemer true true = none ∧
    art2_132_soortBepaald (art2_132_benoemer false false) true none = false ∧
    art2_132_soortBepaald (art2_132_benoemer false true) true none = true ∧
    art2_132_soortBepaald (art2_132_benoemer false false) true (some false) = true ∧
    art2_132_soortBepaald (art2_132_benoemer false false) false none = true ∧
    art2_132_arbeidsovereenkomst true .gereglementeerdeMarkt = false ∧ art2_132_arbeidsovereenkomst true .geen = true ∧ art2_132_arbeidsovereenkomst false .geen = false := by decide

/-- Wat voor functie iemand al heeft. -/
@[artikel "2:132a" 1, artikel "2:132a" 2, artikel "2:142a" 1, artikel "2:142a" 2]
inductive Toezichtsoort where
  | commissaris
  | nietUitvoerendBestuurder
  /-- Lid 2 onder a: lid van een "toezichthoudend orgaan dat bij of krachtens de statuten … is ingesteld"; gelijk aan een commissaris. -/
  | lidStatutairToezichtorgaan
  /-- Bijvoorbeeld bestuurder, of lid van een adviesraad. -/
  | geenToezicht
  deriving DecidableEq, Repr

/-- Een functie die iemand al heeft (art. 2:132a en 2:142a). -/
@[artikel "2:132a" 1, artikel "2:132a" 2, artikel "2:142a" 1, artikel "2:142a" 2]
structure Toezichtfunctie where
  /-- De rechtspersoon is een grote nv, bv of (volgens art. 2:297a) stichting. -/
  bijGroteRechtspersoon : Bool := true
  /-- Voorzitter van de raad, of van een bestuur met niet uitvoerende bestuurders. -/
  voorzitter : Bool := false
  /-- Het nummer van de groep waar de rechtspersoon bij hoort. -/
  groep : Option Nat := none
  /-- Tijdelijk aangesteld door de ondernemingskamer (art. 2:349a lid 2 of 2:356 onder c). -/
  tijdelijkDoorOndernemingskamer : Bool := false
  soort : Toezichtsoort := .commissaris
  /-- Lid 2 onder f: bij een pensioenfonds dat onder de algemene maatregel van bestuur valt: voor hoeveel functies deze volgens die
  maatregel telt, een voorzitterschap inbegrepen. Dat gaat alleen over het tellen: voorzitter blijft voorzitter voor lid 1 onder b van art. 2:132a. -/
  fondstelling : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 2:132a en 2:142a lid 2 onder a, c en e: deze functie doet mee: een toezichtfunctie bij een grote rechtspersoon, en geen tijdelijke
aanstelling. -/
@[artikel "2:132a" 2, artikel "2:142a" 2]
def Toezichtfunctie.doetMee (f : Toezichtfunctie) : Bool :=
  f.bijGroteRechtspersoon && !f.tijdelijkDoorOndernemingskamer && f.soort != .geenToezicht

/-- De functies die meetellen, behalve die bij een pensioenfonds: daarvoor geldt de telling van lid 2 onder f (`fondsfuncties`). -/
@[artikel "2:132a" 2, artikel "2:142a" 2]
def telbareFuncties (fs : List Toezichtfunctie) : List Toezichtfunctie := fs.filter fun f => f.doetMee && f.fondstelling.isNone

/-- Art. 2:132a en 2:142a lid 2 onder f: hoeveel functies de functies bij pensioenfondsen samen zijn, "overeenkomstig de
normering in deze algemene maatregel van bestuur". -/
@[artikel "2:132a" 2, artikel "2:142a" 2]
def fondsfuncties (fs : List Toezichtfunctie) : Nat :=
  ((fs.filter fun f => !f.tijdelijkDoorOndernemingskamer && f.soort != .geenToezicht).filterMap (·.fondstelling)).sum

/-- Het aantal functies, waarbij functies binnen een groep samen een zijn. `dubbel`: een voorzitterschap telt voor twee (art. 2:142a lid 1). -/
@[artikel "2:132a" 2, artikel "2:142a" 1, artikel "2:142a" 2]
def functiegewicht (dubbel : Bool) (fs : List Toezichtfunctie) : Nat :=
  let t := telbareFuncties fs
  let gewicht (v : Bool) : Nat := if dubbel && v then 2 else 1
  ((t.filter (·.groep.isNone)).map fun f => gewicht f.voorzitter).sum + ((t.filterMap (·.groep)).eraseDups.map fun g => gewicht (t.any fun f => f.groep == some g && f.voorzitter)).sum + fondsfuncties fs

/-- Art. 2:132a lid 1, 2:142a lid 1 en 2:166 lid 1: een grote vennootschap: twee balansdata achter elkaar niet binnen de grenzen van art. 2:397, en daarna niet twee keer achter elkaar wel. `jaren`: de cijfers per balansdatum, het oudste vooraan. -/
@[artikel "2:132a" 1, artikel "2:142a" 1, artikel "2:166" 1]
def grootVoorLimiet (jaren : List Jaarcijfers) : Bool := tweeJaarOpRij false (jaren.map fun j => !j.hooguitMiddelgroot)

/-- Art. 2:132a lid 1: hij kan (uitvoerend) bestuurder van een grote nv worden: hij heeft hooguit twee toezichtfuncties en is nergens voorzitter. -/
@[artikel "2:132a" 1, artikel "2:132a" 2]
def art2_132a_kanBestuurder (jaren : List Jaarcijfers) (fs : List Toezichtfunctie) : Bool := !grootVoorLimiet jaren || (decide (functiegewicht false fs ≤ 2) && !fs.any fun f => f.doetMee && f.voorzitter)

/-- Art. 2:142a lid 1: hij kan commissaris of niet uitvoerende bestuurder van een grote nv worden: hij heeft minder dan vijf andere functies, met een voorzitterschap als twee. -/
@[artikel "2:142a" 1, artikel "2:142a" 2]
def art2_142a_kanCommissaris (jaren : List Jaarcijfers) (fs : List Toezichtfunctie) : Bool := !grootVoorLimiet jaren || decide (functiegewicht true fs < 5)

vereist Pensioenwet art "106a" voor fondsfuncties omdat "art. 2:132a en 2:142a lid 2 onder f: de telling bij pensioenfondsen"
vereist WetVerplichteBeroepspensioenregeling art "110ca" voor fondsfuncties omdat "art. 2:132a en 2:142a lid 2 onder f: de telling bij beroepspensioenfondsen"

/-- Wat iemand bij een grote vennootschap wordt. -/
@[artikel "2:132a" 2, artikel "2:142a" 2]
inductive Benoemingsfunctie where
  /-- Bestuurder van een vennootschap die de bestuurstaken niet heeft verdeeld. -/
  | bestuurder
  | uitvoerendBestuurder | nietUitvoerendBestuurder
  | commissaris
  deriving DecidableEq, Repr

/-- Art. 2:132a en 2:142a lid 2 onder d en e: hij kan deze functie krijgen. Een uitvoerende bestuurder valt onder de
grens voor bestuurders, een niet uitvoerende onder die voor commissarissen. Een tijdelijke aanstelling door de
ondernemingskamer (art. 2:349a lid 2 of 2:356 onder c) "geldt … niet als benoeming": daarvoor geldt geen grens. -/
@[artikel "2:132a" 2, artikel "2:142a" 2]
def Benoemingsfunctie.kanKrijgen (b : Benoemingsfunctie) (tijdelijkDoorOndernemingskamer : Bool)
    (jaren : List Jaarcijfers) (fs : List Toezichtfunctie) : Bool :=
  tijdelijkDoorOndernemingskamer || match b with
    | .bestuurder | .uitvoerendBestuurder => art2_132a_kanBestuurder jaren fs
    | .nietUitvoerendBestuurder | .commissaris => art2_142a_kanCommissaris jaren fs

/-- **Wie drie commissariaten heeft, kan nog wel toezichthouder in een bestuur worden, maar geen directeur**, tenzij de
ondernemingskamer hem tijdelijk aanstelt. Een zetel in een toezichtorgaan uit de statuten telt mee, een adviesraad niet,
en een pensioenfonds telt zoals de algemene maatregel van bestuur zegt. -/
theorem art2_132a_aanstelling : let groot : Jaarcijfers := ⟨30000000, 60000000, 300⟩; let j := [groot, groot]; let f : Toezichtfunctie := {}
    Benoemingsfunctie.uitvoerendBestuurder.kanKrijgen false j [f, f, f] = false ∧
    Benoemingsfunctie.bestuurder.kanKrijgen false j [f, f, f] = false ∧
    Benoemingsfunctie.nietUitvoerendBestuurder.kanKrijgen false j [f, f, f] = true ∧
    Benoemingsfunctie.uitvoerendBestuurder.kanKrijgen true j [f, f, f] = true ∧
    Benoemingsfunctie.commissaris.kanKrijgen false j [f, f, f, f, f] = false ∧
    Benoemingsfunctie.commissaris.kanKrijgen true j [f, f, f, f, f] = true ∧
    art2_132a_kanBestuurder j [f, f, { f with soort := .lidStatutairToezichtorgaan }] = false ∧
    art2_132a_kanBestuurder j [f, f, { f with soort := .geenToezicht }] = true ∧
    art2_132a_kanBestuurder j [f, { f with fondstelling := some 1 }] = true ∧
    art2_132a_kanBestuurder j [f, { f with fondstelling := some 2 }] = false ∧
    art2_132a_kanBestuurder j [{ f with fondstelling := some 1, voorzitter := true }] = false ∧
    art2_142a_kanCommissaris j [{ f with fondstelling := some 1, voorzitter := true }, f, f, f] = true ∧
    art2_132a_kanBestuurder j [f, f, { f with fondstelling := some 1, soort := .geenToezicht }] = true ∧
    art2_132a_kanBestuurder j [f, f, { f with fondstelling := some 1, tijdelijkDoorOndernemingskamer := true }] = true := by decide

/-- Art. 2:132a lid 3, 2:142a lid 3 en 2:142b lid 5: een besluit waaraan een nietig benoemde meedeed, blijft geldig, als er verder niets aan mankeert. -/
@[artikel "2:132a" 3, artikel "2:142a" 3, artikel "2:142b" 5]
def besluitMetNietigBenoemde (_benoemingNietig : Bool) (overigeGebreken : Besluitgebreken) : Geldigheid := overigeGebreken.geldigheid

/-- **Een directeur van een groot bedrijf mag er twee commissariaten bij hebben, en geen enkel voorzitterschap.** Een beroepscommissaris stopt bij vijf, waarbij een voorzittershamer dubbel telt. Vijf functies in één concern zijn er één. -/
theorem art2_132a_stapelen : let groot : Jaarcijfers := ⟨30000000, 60000000, 300⟩; let klein : Jaarcijfers := ⟨1, 1, 1⟩; let j := [groot, groot]; let f : Toezichtfunctie := {}
    art2_132a_kanBestuurder j [f, f] = true ∧ art2_132a_kanBestuurder j [f, f, f] = false ∧ art2_132a_kanBestuurder j [{ f with voorzitter := true }] = false ∧ art2_132a_kanBestuurder [groot] [f, f, f] = true ∧ art2_132a_kanBestuurder [groot, groot, klein] [f, f, f] = false ∧
    art2_132a_kanBestuurder [groot, groot, klein, klein] [f, f, f] = true ∧ art2_132a_kanBestuurder j [f, f, { f with bijGroteRechtspersoon := false }] = true ∧ art2_132a_kanBestuurder j [f, f, { f with tijdelijkDoorOndernemingskamer := true, voorzitter := true }] = true ∧
    art2_132a_kanBestuurder j [f, { f with groep := some 1 }, { f with groep := some 1 }, { f with groep := some 1 }] = true ∧ art2_132a_kanBestuurder j [f, { f with groep := some 1 }, { f with groep := some 2 }] = false ∧
    art2_142a_kanCommissaris j [f, f, f, f] = true ∧ art2_142a_kanCommissaris j [f, f, f, f, f] = false ∧ art2_142a_kanCommissaris j [f, f, f, { f with voorzitter := true }] = false ∧ art2_142a_kanCommissaris j [f, f, { f with voorzitter := true }] = true ∧
    art2_142a_kanCommissaris j [f, f, f, { f with groep := some 1 }, { f with groep := some 1, voorzitter := true }] = false ∧ art2_142a_kanCommissaris [klein, klein] [f, f, f, f, f] = true ∧ besluitMetNietigBenoemde true {} = .geldig ∧
    besluitMetNietigBenoemde true { totstandkomingsgebrek := true } = .vernietigbaar := by decide

/-- Art. 2:134 lid 1 en 2:144 lid 1: wie mag schorsen en ontslaan: wie benoemt. Een uitvoerende bestuurder kan ook door het bestuur worden geschorst. -/
@[artikel "2:134" 1]
def art2_134_mag (door benoemer : Vennootschapsorgaan) (ontslag takenVerdeeld betrokkeneUitvoerend : Bool) : Bool := door == benoemer || (!ontslag && door == .bestuur && bestuurKanSchorsen takenVerdeeld betrokkeneUitvoerend)

/-- Art. 2:134 lid 2 en 2:144 lid 2: de zwaardere meerderheid voor ontslag in de statuten is niet te zwaar: hooguit twee derde van de stemmen, die hooguit iets meer dan de helft van het kapitaal hoeven te vertegenwoordigen. Beide in procenten; de grens "meer dan de
helft" is als vijftig ingevuld. De wet noemt ook een vergadering "waarin een bepaald gedeelte van het kapitaal is
vertegenwoordigd", maar begrenst alleen "deze versterkte meerderheid" (leeskeuze: een opkomsteis heeft
hier geen eigen grens; andere lezing: hoger dan de helft kan zij niet zijn). -/
@[artikel "2:134" 2, artikel "2:144" 2]
def ontslagdrempelToegestaan (stemmenNoemer stemmenTeller kapitaalNoemer kapitaalTeller : Nat) : Bool := decide (3 * stemmenTeller ≤ 2 * stemmenNoemer ∧ 2 * kapitaalTeller ≤ kapitaalNoemer)

/-- Art. 2:134 lid 3 en 2:144 lid 2: de rechter kan de arbeidsovereenkomst van een ontslagen bestuurder of commissaris niet laten herstellen. -/
@[artikel "2:134" 3, artikel "2:144" 2]
def herstelArbeidsovereenkomstMogelijk (bestuurderOfCommissaris : Bool) : Bool := !bestuurderOfCommissaris

/-- Art. 2:134 lid 4, derde zin, en dezelfde zin bij commissarissen, de bv, en de stichting: "In de statuten kan nader worden bepaald wanneer sprake is van belet." Zeggen zij niets, dan beslist het gewone begrip (oordeel). -/
@[artikel "2:134" 4, artikel "2:142" 4, artikel "2:244" 4, artikel "2:252" 4, artikel "2:291" 5, artikel "2:292a" 5]
def isBelet (volgensStatuten : Option Bool) (volgensGewoonBegrip : Bool) : Bool := volgensStatuten.getD volgensGewoonBegrip

/-- **De statuten kunnen een vakantie van een maand tot belet maken, ook als dat gewoonlijk niet zo heet**, en omgekeerd. -/
theorem belet_volgensStatuten (g : Bool) : isBelet (some true) g = true ∧ isBelet (some false) g = false ∧ isBelet none g = g := ⟨rfl, rfl, rfl⟩

/-- Art. 2:134 lid 4 en 2:142 lid 4: de regeling voor als er tijdelijk niemand is: verplicht voor het geval dat allen ontbreken, vrij voor het geval van enkelen. Wie volgens een statutaire regeling invalt, geldt voor die daden als bestuurder of commissaris, ook als de statuten alleen iets regelen
voor het ontbreken van enkelen. Uitkomst: (statuten in orde, invaller telt als lid). Zo ook art. 2:44 lid 5 en 2:47 lid 5. -/
@[artikel "2:134" 4, artikel "2:142" 4]
def beletregeling (geregeldVoorAllen handeltVolgensRegeling : Bool) : Bool × Bool := art2_44_en_47_belet geregeldVoorAllen handeltVolgensRegeling

/-- **Een bestuurder kan altijd weg, en niet via de rechter terug.** De statuten mogen de drempel niet hoger leggen dan twee derde. Het bestuur kan een uitvoerende collega schorsen, niet ontslaan. Statuten zonder invalregeling voor het hele bestuur voldoen niet, maar wie volgens een regeling voor enkelen invalt, telt toch als bestuurder. -/
theorem art2_134_weg : art2_134_mag .algemeneVergadering .algemeneVergadering true false false = true ∧ art2_134_mag .raadVanCommissarissen .algemeneVergadering true false false = false ∧ art2_134_mag .bestuur .algemeneVergadering false true true = true ∧
    art2_134_mag .bestuur .algemeneVergadering true true true = false ∧ art2_134_mag .bestuur .algemeneVergadering false true false = false ∧ art2_134_mag .raadVanCommissarissen .algemeneVergadering false true true = false ∧
    ontslagdrempelToegestaan 3 2 2 1 = true ∧ ontslagdrempelToegestaan 4 3 2 1 = false ∧ ontslagdrempelToegestaan 3 2 3 2 = false ∧
    herstelArbeidsovereenkomstMogelijk true = false ∧ herstelArbeidsovereenkomstMogelijk false = true ∧ beletregeling false true = (false, true) ∧ beletregeling false false = (false, false) ∧ beletregeling true true = (true, true) ∧ beletregeling true false = (true, false) := by decide

/-! ## Faillissement aanvragen en zaken met jezelf (art. 2:136 en 2:137) -/

/-- Art. 2:136: het bestuur mag het faillissement aanvragen: met opdracht van de algemene vergadering, of als de statuten het toestaan. -/
@[artikel "2:136"]
def art2_136_magAangifte (opdrachtVergadering statutenLatenToe : Bool) : Bool := opdrachtVergadering || statutenLatenToe

/-- Met wie de nv handelt, naast haar enige aandeelhouder of de gemeenschap waar alle aandelen in vallen. -/
@[artikel "2:137" 1]
inductive Zelfwederpartij where
  /-- "de houder van alle aandelen" -/
  | houder
  /-- Zijn echtgenoot of geregistreerde partner; alleen als alle aandelen in hun gemeenschap vallen, is die "een deelgenoot". -/
  | partner
  | ander
  deriving DecidableEq, Repr

/-- Een rechtshandeling van een nv die misschien met zichzelf handelt. -/
@[artikel "2:137" 1, artikel "2:137" 2]
structure Zelfhandeling where
  /-- Alle aandelen; die van de nv en haar dochters tellen niet mee. -/
  bezit : List Aandelenbezit
  wederpartij : Zelfwederpartij := .houder
  /-- De nv werd vertegenwoordigd door deze aandeelhouder of zijn partner in de gemeenschap. -/
  doorAandeelhouder : Bool := true
  schriftelijk : Bool := false
  /-- Lid 2: onder de afgesproken voorwaarden een gewone bedrijfshandeling. -/
  gewoneBedrijfsuitoefening : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:137 lid 1: alle aandelen vallen in één gemeenschap, zonder die van de nv en haar dochters. -/
@[artikel "2:137" 1]
def alleAandelenInGemeenschap (bezit : List Aandelenbezit) : Bool :=
  match bezit.filter fun b => !b.vennootschapOfDochter && decide (0 < b.aandelen) with
  | [] => false
  | b :: bs => b.gemeenschap.isSome && bs.all (·.gemeenschap == b.gemeenschap)

/-- Art. 2:137 lid 1: de handeling is "jegens de houder van alle aandelen … of jegens een deelgenoot". -/
@[artikel "2:137" 1]
def Zelfhandeling.metZichzelf (z : Zelfhandeling) : Bool := match z.wederpartij with
  | .houder => eenAandeelhouder z.bezit
  | .partner => alleAandelenInGemeenschap z.bezit
  | .ander => false

/-- Art. 2:137: hoe de handeling ervoor staat: zonder geschrift is zij vernietigbaar ten behoeve van de nv. -/
@[artikel "2:137" 1, artikel "2:137" 2]
def Zelfhandeling.geldigheid (z : Zelfhandeling) : Geldigheid :=
  if z.metZichzelf && z.doorAandeelhouder && !z.schriftelijk && !z.gewoneBedrijfsuitoefening then .vernietigbaar else .geldig

/-- Art. 2:137 lid 1 en 2:247 lid 1, laatste zin: de handeling kan voor deze partij worden vernietigd: alleen "ten behoeve van de vennootschap". -/
@[artikel "2:137" 1, artikel "2:247" 1]
def Zelfhandeling.vernietigbaarVoor (z : Zelfhandeling) (voorVennootschap : Bool) : Bool := z.geldigheid == .vernietigbaar && voorVennootschap

/-- **De enige aandeelhouder die iets van zijn eigen vennootschap kocht zonder papier, kan daar zelf niet vanaf; de vennootschap wel.** -/
theorem art2_137_nietVoorHemzelf : let z : Zelfhandeling := { bezit := [{ houder := 1, aandelen := 100 }] }
    z.vernietigbaarVoor true = true ∧ z.vernietigbaarVoor false = false ∧ ({ z with schriftelijk := true } : Zelfhandeling).vernietigbaarVoor true = false := by decide

/-- **Verkoopt de enige aandeelhouder namens de nv iets aan zijn partner, dan moet dat alleen op papier als de aandelen
van hen samen zijn.** -/
theorem art2_137_partner : let a : Aandelenbezit := { houder := 1, aandelen := 100 }; let samen := { a with gemeenschap := some 3 }
    Zelfhandeling.geldigheid { bezit := [samen], wederpartij := .partner } = .vernietigbaar ∧
    Zelfhandeling.geldigheid { bezit := [a], wederpartij := .partner } = .geldig ∧
    Zelfhandeling.geldigheid { bezit := [samen], wederpartij := .ander } = .geldig ∧
    Zelfhandeling.geldigheid { bezit := [samen, { houder := 9, aandelen := 5, vennootschapOfDochter := true }], wederpartij := .partner } = .vernietigbaar ∧
    Zelfhandeling.geldigheid { bezit := [samen, { houder := 2, aandelen := 50, gemeenschap := some 3 }], wederpartij := .partner } = .vernietigbaar ∧
    Zelfhandeling.geldigheid { bezit := [samen, { houder := 2, aandelen := 1 }], wederpartij := .partner } = .geldig ∧
    Zelfhandeling.geldigheid { bezit := [samen, { houder := 2, aandelen := 0 }], wederpartij := .partner } = .vernietigbaar ∧
    Zelfhandeling.geldigheid { bezit := [], wederpartij := .partner } = .geldig := by decide

/-- **Wie als enige eigenaar zijn auto aan zijn eigen nv verkoopt, moet dat op papier zetten.** Anders kan de curator de koop ongedaan maken. Een krant kopen in de eigen kiosk hoeft niet zwart op wit. -/
theorem art2_137_auto : let a : Aandelenbezit := { houder := 1, aandelen := 100 }
    Zelfhandeling.geldigheid { bezit := [a] } = .vernietigbaar ∧ Zelfhandeling.geldigheid { bezit := [a], schriftelijk := true } = .geldig ∧ Zelfhandeling.geldigheid { bezit := [a], gewoneBedrijfsuitoefening := true } = .geldig ∧
    Zelfhandeling.geldigheid { bezit := [a, { houder := 2, aandelen := 1 }] } = .geldig ∧ Zelfhandeling.geldigheid { bezit := [a], doorAandeelhouder := false } = .geldig ∧
    Zelfhandeling.geldigheid { bezit := [{ a with gemeenschap := some 3 }, { houder := 2, aandelen := 50, gemeenschap := some 3 }] } = .vernietigbaar ∧
    art2_136_magAangifte false false = false ∧ art2_136_magAangifte true false = true ∧ art2_136_magAangifte false true = true := by decide

/-! ## Aansprakelijk bij faillissement (art. 2:138) -/

/-- Art. 2:138 lid 6: dit gedrag viel in "de periode van drie jaren voorafgaande aan het faillissement": de dag van het
faillissement zelf telt niet mee, dezelfde datum drie jaar eerder wel. -/
@[artikel "2:138" 6]
def art2_138_binnenDrieJaar (gedrag failliet : Dag) : Bool := decide (gedrag < failliet ∧ failliet ≤ Kalender.jarenLater gedrag 3)

/-- Een verplichting uit art. 2:10 of 2:394, met wat het bestuur deed. -/
@[artikel "2:138" 2]
inductive Cijferplicht where
  /-- Art. 2:10 lid 1, zoals het er op deze dag voor stond: (gevoerd naar de eisen, rechten en verplichtingen kenbaar uit de administratie, en
  uit de bewaarde stukken). -/
  | administratie (op : Dag) (naarEisen kenbaar kenbaarUitBewaardeStukken : Bool)
  /-- Art. 2:10 lid 2: de dag waarop balans en staat van baten en lasten op papier stonden. -/
  | balans (eindeBoekjaar : Dag) (opPapier : Option Dag)
  /-- Art. 2:10 lid 3: een stuk is weggedaan; `eindeTermijn`: de dag waarop de zeven jaar zijn verstreken. -/
  | bewaren (eindeTermijn weggedaan : Dag)
  /-- Art. 2:394 lid 1 en 3. `gepubliceerd`: op de voorgeschreven wijze, bij een beursvennootschap ook via de AFM (lid 8 onder a; zie
  `art2_394_openbaarGemaakt`). `eerderOnvastgesteld`: een eerdere publicatie van de nog niet vastgestelde jaarrekening (lid 2). -/
  | publicatie (eindeBoekjaar : Dag) (vastgesteld gepubliceerd : Option Dag) (eerderOnvastgesteld : Option Dag := none)
  /-- Art. 2:394 lid 2: de laatste dag om de jaarrekening op te maken. `opgemaakteGepubliceerd`: het bestuur maakte de opgemaakte jaarrekening
  onverwijld openbaar, met de vermelding dat zij nog niet is vastgesteld. Een beursvennootschap kan ook de mededeling aan de AFM doen (lid 8
  onder b). -/
  | nietVastgesteld (opmaakTot : Dag) (vastgesteld : Option Dag) (opgemaakteGepubliceerd : Bool) (n : Notering) (gemeldAanAfm : Bool)
  /-- Art. 2:394 lid 2, tweede zin: de bevelen uit een uitspraak die de jaarrekening vernietigde. -/
  | bevelen (uitspraak : Dag) (gedeponeerd : Option Dag) (uitspraakVermeld : Bool)
  /-- Art. 2:394 lid 4 en 8 onder c: het bestuursverslag (`none`) of een gegeven van art. 2:392, dat "gelijktijdig met" de jaarrekening
  openbaar moet worden. `op`: de dag waarop de jaarrekening openbaar werd. -/
  | nevenstuk (op : Dag) (gegeven : Option OverigGegeven) (tegelijkGepubliceerd terInzageMetAfschriftEnOpgaaf : Bool) (n : Notering)
      (viaAfm : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:138 lid 2: de dagen waarop het bestuur in verzuim raakte: telkens de eerste dag na een termijn. Een lege lijst: het voldeed.
Bij de publicatie zijn er twee plichten, elk met een eigen schending: lid 1, binnen acht dagen na de vaststelling, en lid 3, binnen twaalf
maanden na het boekjaar. Voor lid 3 telt ook de publicatie van lid 2, van een nog niet vastgestelde jaarrekening; een latere vaststelling
maakt die niet ongedaan, maar begint wel de termijn van lid 1. Art. 2:394 lid 2 geeft na de twee maanden geen termijn maar zegt "onverwijld". Leeskeuze: wie dat naliet, is vanaf de eerste dag na die twee
maanden in verzuim; andere lezing: pas enkele dagen later. Of een publicatie onverwijld was, is een oordeel (invoer). -/
@[artikel "2:138" 2]
def Cijferplicht.geschondenOp : Cijferplicht → List Dag
  | .administratie op e k b => if art2_10_administratieNageleefd e k b then [] else [op]
  | .balans e op => if art2_10_lid2_opTijd e op then [] else [maandenNaAfloop e 6 + 1]
  | .bewaren t weg => if art2_10_bewaringNageleefd .bestuurRechtspersoon true false t weg then [] else [weg]
  | .publicatie e v op eerder =>
    let lid1 := match v with
      | none => []
      | some d => if op.any fun p => decide (d ≤ p ∧ p ≤ art2_394_lid1_uiterlijk d) then [] else [art2_394_lid1_uiterlijk d + 1]
    let jaargrens := art2_394_uiterlijk e none
    lid1 ++ if op.any (· ≤ jaargrens) || eerder.any (· ≤ jaargrens) then [] else [jaargrens + 1]
  | .nietVastgesteld t v g n afm =>
    let teLaat := uiterlijkNaAfloop t 2 + 1
    if art2_394_nietVastgesteld t teLaat (v.any (· < teLaat)) g true n.beurs afm then [] else [teLaat]
  | .bevelen u g vermeld => if art2_394_bevelenTijdig u g vermeld then []
    else [(AlgemeneTermijnenwet.einddag u (.maanden 2)).getD (Kalender.maandenLater u 2) + 1]
  | .nevenstuk op g tegelijk inzage n afm => if art2_394_nevenstukken g tegelijk inzage inzage n.beurs afm then [] else [op]

/-- De verplichting komt uit art. 2:10, dat via art. 3:15i ook voor een vof of cv geldt; art. 2:394 niet. -/
@[artikel "2:138" 2]
def Cijferplicht.uitArt10 : Cijferplicht → Bool
  | .administratie .. | .balans .. | .bewaren .. => true
  | .publicatie .. | .nietVastgesteld .. | .bevelen .. | .nevenstuk .. => false

/-- Een mogelijk verzuim van het bestuur. -/
@[artikel "2:138" 2]
structure Cijferverzuim where
  plicht : Cijferplicht
  /-- "Een onbelangrijk verzuim", bijvoorbeeld een dag te laat (oordeel, per verzuim). -/
  onbelangrijk : Bool := false
  /-- Het gaat om de administratie van een vof of cv (art. 3:15i) waarvan de nv vennoot is; `some b`: zij is al dan niet "volledig aansprakelijk
  vennoot". -/
  vanPersonenvennootschap : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:138 lid 2 en 6: dit verzuim telt: het is niet onbelangrijk en een schending ontstond in de drie jaar voor het
faillissement. Loopt de termijn dan nog, dan is er geen verzuim. Leeskeuze: het gaat om de dag waarop het verzuim
ontstond; andere lezing: wie jaren niets herstelt, blijft elke dag in verzuim. -/
@[artikel "2:138" 2, artikel "2:138" 6]
def Cijferverzuim.telt (v : Cijferverzuim) (failliet : Dag) : Bool :=
  !v.onbelangrijk && v.vanPersonenvennootschap.all (· && v.plicht.uitArt10) &&
    v.plicht.geschondenOp.any (art2_138_binnenDrieJaar · failliet)

/-- Het bestuur van een failliete nv. -/
@[artikel "2:138" 1, artikel "2:138" 2]
structure Bestuursbeleid where
  /-- De dag van het faillissement. -/
  failliet : Dag
  /-- Een dag waarop het bestuur zijn taak bewezen "kennelijk onbehoorlijk" vervulde; `none`: niet bewezen. Duurde het langer, dan een dag binnen de drie jaar van lid 6, als die erbij is. -/
  kennelijkOnbehoorlijk : Option Dag := none
  /-- Aannemelijk dat dit een belangrijke oorzaak van het faillissement is; `some false`: het tegendeel is aannemelijk; `none`: niets. -/
  belangrijkeOorzaak : Option Bool := none
  /-- De verplichtingen uit art. 2:10, 2:394 en 3:15i die aan de orde zijn. -/
  cijfers : List Cijferverzuim := []
  deriving DecidableEq, Repr

/-- Art. 2:138 lid 1 en 6: het bestuur vervulde zijn taak kennelijk onbehoorlijk in de drie jaar voor het faillissement.
-/
@[artikel "2:138" 1, artikel "2:138" 6]
def Bestuursbeleid.kennelijkInPeriode (b : Bestuursbeleid) : Bool := b.kennelijkOnbehoorlijk.any (art2_138_binnenDrieJaar · b.failliet)

/-- Art. 2:138 lid 2: het bestuur voldeed niet aan art. 2:10 of 2:394 (of een vof of cv van de nv niet aan art. 3:15i),
met een verzuim dat telt. -/
@[artikel "2:138" 2]
def Bestuursbeleid.verzuim (b : Bestuursbeleid) : Bool := b.cijfers.any (·.telt b.failliet)

/-- Art. 2:138 lid 1, 2 en 6: het bestuur is aansprakelijk voor het tekort. Een verzuim maakt de taakvervulling
onbehoorlijk en doet vermoeden dat zij een belangrijke oorzaak is. Gedrag van voor de drie jaar telt niet. -/
@[artikel "2:138" 1, artikel "2:138" 2, artikel "2:138" 6]
def Bestuursbeleid.aansprakelijk (b : Bestuursbeleid) : Bool := (b.kennelijkInPeriode || b.verzuim) && b.belangrijkeOorzaak.getD b.verzuim

/-- **Wie te laat zijn cijfers publiceert, moet bewijzen dat het faillissement een andere oorzaak had.** Ook acht dagen
na de vaststelling is een grens. Loopt de termijn bij het faillissement nog, of is het verzuim te oud of onbelangrijk,
dan helpt het de curator niet. Leeskeuze: wie de cijfers over 2010 nooit publiceerde, raakte in 2012 in verzuim, te lang geleden voor een faillissement in 2026; andere lezing: dat verzuim duurt voort. -/
theorem art2_138_publicatie : let e := Datum.nr ⟨2024, 12, 31⟩; let f := Datum.nr ⟨2026, 9, 1⟩
    let na (failliet : Dag) (p : Cijferplicht) : Bestuursbeleid := { failliet, cijfers := [{ plicht := p }] }
    (na f (.publicatie e none (some (Datum.nr ⟨2026, 1, 1⟩)))).aansprakelijk = true ∧
    (na f (.publicatie e none (some (Datum.nr ⟨2025, 12, 31⟩)))).aansprakelijk = false ∧
    (na f (.publicatie e none none)).aansprakelijk = true ∧
    (na (Datum.nr ⟨2025, 12, 31⟩) (.publicatie e none none)).aansprakelijk = false ∧
    (na f (.publicatie (Datum.nr ⟨2010, 12, 31⟩) none none)).aansprakelijk = false ∧
    (na f (.publicatie e (some (Datum.nr ⟨2025, 3, 3⟩)) (some (Datum.nr ⟨2025, 3, 11⟩)))).aansprakelijk = false ∧
    (na f (.publicatie e (some (Datum.nr ⟨2025, 3, 3⟩)) (some (Datum.nr ⟨2025, 3, 12⟩)))).aansprakelijk = true ∧
    (na f (.nietVastgesteld (Datum.nr ⟨2025, 5, 31⟩) none false .geen false)).aansprakelijk = true ∧
    (na f (.nietVastgesteld (Datum.nr ⟨2025, 5, 31⟩) none true .geen false)).aansprakelijk = false ∧
    (na f (.nietVastgesteld (Datum.nr ⟨2025, 5, 31⟩) (some (Datum.nr ⟨2025, 7, 1⟩)) false .geen false)).aansprakelijk = false ∧
    ({ na f (.publicatie e none none) with belangrijkeOorzaak := some false } : Bestuursbeleid).aansprakelijk = false ∧
    Bestuursbeleid.aansprakelijk { failliet := f, cijfers := [{ plicht := .publicatie e none none, onbelangrijk := true }] } = false := by decide +kernel

/-- **Ook wie het bestuursverslag vergeet of een vonnis over de jaarrekening niet deponeert, heeft het vermoeden tegen.** Een
beursfonds kan volstaan met een melding aan de AFM, een andere nv niet. Het bestuursverslag mag ook op kantoor ter inzage liggen,
de accountantsverklaring niet. -/
theorem art2_138_nevenstukken : let f := Datum.nr ⟨2026, 9, 1⟩; let d := Datum.nr ⟨2025, 7, 1⟩; let markt := Notering.gereglementeerdeMarkt
    let na (p : Cijferplicht) : Bool := Bestuursbeleid.aansprakelijk { failliet := f, cijfers := [{ plicht := p }] }
    let verklaring := some OverigGegeven.accountantsverklaring
    na (.nietVastgesteld (d - 31) none false markt true) = false ∧ na (.nietVastgesteld (d - 31) none false markt false) = true ∧
    na (.nietVastgesteld (d - 31) none false .geen true) = true ∧
    na (.nevenstuk d none false false .geen false) = true ∧ na (.nevenstuk d none true false .geen false) = false ∧
    na (.nevenstuk d none false true .geen false) = false ∧ na (.nevenstuk d verklaring false true .geen false) = true ∧
    na (.nevenstuk d none false false markt true) = false ∧ na (.nevenstuk d none false false .geen true) = true ∧
    na (.bevelen d (some (Datum.nr ⟨2025, 9, 1⟩)) true) = false ∧ na (.bevelen d (some (Datum.nr ⟨2025, 9, 2⟩)) true) = true ∧
    na (.bevelen d (some d) false) = true ∧ na (.bevelen (f - 10) none true) = false ∧
    (Cijferplicht.bevelen d none true).geschondenOp = [Datum.nr ⟨2025, 9, 2⟩] ∧
    Bestuursbeleid.aansprakelijk { failliet := f, cijfers := [⟨.bevelen d none true, false, some true⟩] } = false ∧
    Bestuursbeleid.aansprakelijk { failliet := f, cijfers := [⟨.nevenstuk d none false false .geen false, false, some true⟩] } = false := by
  decide +kernel

/-- **Het verzuim begint op de dag na de laatste dag van de termijn**: voor de balans over 2024 op 1 juli 2025, voor de publicatie op 1 januari
2026. Wie op de dag van de vaststelling zelf publiceert, is op tijd; wie een dag na de twee maanden van art. 2:394 lid 2 vaststelt, niet. -/
theorem art2_138_beginVerzuim : let e := Datum.nr ⟨2024, 12, 31⟩; let v := Datum.nr ⟨2025, 3, 3⟩
    (Cijferplicht.balans e none).geschondenOp = [Datum.nr ⟨2025, 7, 1⟩] ∧
    (Cijferplicht.publicatie e none none).geschondenOp = [Datum.nr ⟨2026, 1, 1⟩] ∧
    (Cijferplicht.publicatie e (some v) (some v)).geschondenOp = [] ∧
    (Cijferplicht.publicatie e (some v) (some (v - 1))).geschondenOp = [Datum.nr ⟨2025, 3, 12⟩] ∧
    (Cijferplicht.nietVastgesteld (Datum.nr ⟨2025, 5, 31⟩) none false .geen false).geschondenOp = [Datum.nr ⟨2025, 8, 1⟩] ∧
    (Cijferplicht.nietVastgesteld (Datum.nr ⟨2025, 5, 31⟩) (some (Datum.nr ⟨2025, 7, 31⟩)) false .geen false).geschondenOp = [] ∧
    (Cijferplicht.nietVastgesteld (Datum.nr ⟨2025, 5, 31⟩) (some (Datum.nr ⟨2025, 8, 1⟩)) false .geen false).geschondenOp =
      [Datum.nr ⟨2025, 8, 1⟩] := by
  decide +kernel

/-- **Wie twee termijnen miste, ontkomt niet omdat een van de twee te lang geleden is.** De cijfers over 2022 moesten in februari 2023 openbaar zijn
en uiterlijk eind 2023; alleen de tweede grens ligt binnen drie jaar voor het faillissement. Bij een late vaststelling van de cijfers over 2020 is het
andersom. Zijn beide te oud, dan telt geen van beide. -/
theorem art2_138_tweeTermijnen : let f := Datum.nr ⟨2026, 9, 1⟩
    let na (jaar : Nat) (vastgesteld : Dag) (gepubliceerd : Option Dag) : Bool := Bestuursbeleid.aansprakelijk
      { failliet := f, cijfers := [{ plicht := .publicatie (Datum.nr ⟨jaar, 12, 31⟩) (some vastgesteld) gepubliceerd }] }
    na 2022 (Datum.nr ⟨2023, 2, 1⟩) none = true ∧ na 2022 (Datum.nr ⟨2023, 2, 1⟩) (some (Datum.nr ⟨2023, 12, 1⟩)) = false ∧
    na 2020 (Datum.nr ⟨2024, 2, 1⟩) none = true ∧ na 2020 (Datum.nr ⟨2024, 2, 1⟩) (some (Datum.nr ⟨2024, 2, 5⟩)) = false ∧
    na 2020 (Datum.nr ⟨2021, 2, 1⟩) none = false := by decide +kernel

/-- **Wie de nog niet vastgestelde cijfers op tijd openbaar maakte, raakt niet met terugwerkende kracht in verzuim als de vaststelling
pas na twaalf maanden komt.** Wel moet hij de vastgestelde jaarrekening dan binnen acht dagen publiceren. Was er eerder niets
gepubliceerd, dan was het na twaalf maanden al te laat. -/
theorem art2_138_lateVaststelling : let e := Datum.nr ⟨2024, 12, 31⟩; let aug := Datum.nr ⟨2025, 8, 1⟩; let v := Datum.nr ⟨2026, 2, 1⟩
    (Cijferplicht.publicatie e none none (some aug)).geschondenOp = [] ∧
    (Cijferplicht.publicatie e (some v) (some aug)).geschondenOp = [Datum.nr ⟨2026, 2, 10⟩] ∧
    (Cijferplicht.publicatie e (some v) none (some aug)).geschondenOp = [Datum.nr ⟨2026, 2, 10⟩] ∧
    (Cijferplicht.publicatie e (some v) (some (v + 8)) (some aug)).geschondenOp = [] ∧
    (Cijferplicht.publicatie e (some v) (some (v + 9)) (some aug)).geschondenOp = [Datum.nr ⟨2026, 2, 10⟩] ∧
    (Cijferplicht.publicatie e (some v) (some (v + 8))).geschondenOp = [Datum.nr ⟨2026, 1, 1⟩] ∧
    (Cijferplicht.publicatie e (some v) none).geschondenOp = [Datum.nr ⟨2026, 2, 10⟩, Datum.nr ⟨2026, 1, 1⟩] ∧
    (Cijferplicht.publicatie e none none (some (Datum.nr ⟨2025, 12, 31⟩))).geschondenOp = [] ∧
    (Cijferplicht.publicatie e none none (some (Datum.nr ⟨2026, 1, 1⟩))).geschondenOp = [Datum.nr ⟨2026, 1, 1⟩] := by
  decide +kernel

/-- **Ook wie geen balans maakt of stukken te vroeg weggooit, heeft het vermoeden tegen.** Eén onbelangrijk verzuim dekt
een ander, ernstig verzuim niet toe. Bij een vof telt alleen de administratie, en alleen als de nv daar volledig
aansprakelijk vennoot is. -/
theorem art2_138_administratie : let e := Datum.nr ⟨2024, 12, 31⟩; let f := Datum.nr ⟨2026, 9, 1⟩; let d := Datum.nr ⟨2026, 1, 1⟩
    let na (vs : List Cijferverzuim) : Bool := Bestuursbeleid.aansprakelijk { failliet := f, cijfers := vs }
    let slecht : Cijferplicht := .administratie d true false true; let laat : Cijferplicht := .publicatie e none (some d)
    na [⟨slecht, false, none⟩] = true ∧ na [⟨.administratie d false true true, false, none⟩] = true ∧
    na [⟨.administratie d true true false, false, none⟩] = true ∧
    na [⟨.administratie d true true true, false, none⟩] = false ∧
    na [⟨.balans e none, false, none⟩] = true ∧ na [⟨.balans e (some (Datum.nr ⟨2025, 6, 30⟩)), false, none⟩] = false ∧
    na [⟨.balans e (some (Datum.nr ⟨2025, 7, 1⟩)), false, none⟩] = true ∧
    na [⟨.bewaren (d + 1) d, false, none⟩] = true ∧ na [⟨.bewaren d d, false, none⟩] = false ∧
    na [⟨laat, true, none⟩] = false ∧ na [⟨laat, true, none⟩, ⟨slecht, false, none⟩] = true ∧
    na [⟨slecht, false, some true⟩] = true ∧ na [⟨slecht, false, some false⟩] = false ∧
    na [⟨laat, false, some true⟩] = false := by decide +kernel

/-- Iemand die de curator aanspreekt. -/
@[artikel "2:138" 3, artikel "2:138" 7]
structure Aangesprokene where
  bestuurder : Bool := true
  /-- Hij bepaalde (mede) het beleid "als ware hij bestuurder". -/
  feitelijkBeleidsbepaler : Bool := false
  /-- Bewindvoerder benoemd door de rechter, of bestuurder aangesteld door de ondernemingskamer (art. 2:356 onder c). -/
  doorRechterAangesteld : Bool := false
  /-- Die aanstelling is er een van de ondernemingskamer tot bestuurder, niet die van een bewindvoerder. Alleen art. 2:138 lid 7 en 2:248 lid 7 zonderen ook hem uit. -/
  alsBestuurderOK : Bool := false
  /-- Hij bewijst dat het onbehoorlijke bestuur niet aan hem is te wijten. -/
  nietTeWijten : Bool := false
  /-- Hij bewijst dat hij niet nalatig was in het afwenden van de gevolgen. -/
  nietNalatig : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:138 lid 3 en 7: hij is mee aansprakelijk. Net als bij art. 2:9 zijn beide verweren nodig; hier moet hij ze bewijzen. -/
@[artikel "2:138" 3, artikel "2:138" 7]
def Aangesprokene.meeAansprakelijk (a : Aangesprokene) : Bool := (a.bestuurder || a.feitelijkBeleidsbepaler) && !a.doorRechterAangesteld && art2_9_aansprakelijk true (!a.nietTeWijten) (!a.nietNalatig)

/-- Art. 2:138 lid 1, 4 en 6: wat de curator van één bestuurder kan vorderen: het hele tekort, tenzij de rechter het totaal of zijn deel matigt. Verrekenen met een vordering op de nv kan niet en kwijting helpt niet. -/
@[artikel "2:138" 1, artikel "2:138" 4, artikel "2:138" 6]
def art2_138_bedrag (schulden baten : Nat) (gematigdTotaal gematigdVoorHem : Option Nat) (_vorderingOpNv : Nat) (_kwijting : Bool) : Nat :=
  let tekort := schulden - baten
  let totaal := min tekort (gematigdTotaal.getD tekort)
  (VerdelingAansprakelijkheid.hoofdelijk.teVorderen (min totaal (gematigdVoorHem.getD totaal)) 1).1

/-- Waarom de rechter matigt. -/
@[artikel "2:138" 4]
inductive Matigingsgrond where
  /-- Voor allen: aard en ernst van het onbehoorlijke bestuur, de andere oorzaken, de afwikkeling. -/
  | aardErnstOorzakenAfwikkeling
  /-- Voor één bestuurder: hoe kort hij in functie was toen het misging. -/
  | tijdInFunctie
  deriving DecidableEq, Repr

/-- Art. 2:138 lid 4: de grond kan het bedrag van alle bestuurders verlagen; anders alleen dat van één. -/
@[artikel "2:138" 4]
def Matigingsgrond.voorAllen (m : Matigingsgrond) : Bool := m == .aardErnstOorzakenAfwikkeling

/-- Art. 2:138 lid 5: is het tekort nog niet bekend, dan kan de rechter een staat laten opmaken (de schadestaatprocedure). -/
@[artikel "2:138" 5]
def art2_138_lid5_staat (tekortBekend : Bool) : Bool := !tekortBekend

vereist WetboekVanBurgerlijkeRechtsvordering art "612" voor art2_138_lid5_staat omdat "art. 2:138 lid 5: de zesde titel van het tweede boek, over de schadestaat"

/-- **Ook wie niet in het handelsregister stond maar wel de baas speelde, betaalt mee.** Zeggen dat een ander de administratie deed, is niet genoeg: hij moet ook hebben ingegrepen. Kwijting van de aandeelhouders helpt niet tegen de curator. -/
theorem art2_138_schaduwbaas (v : Nat) (k : Bool) : Aangesprokene.meeAansprakelijk {} = true ∧ Aangesprokene.meeAansprakelijk { bestuurder := false } = false ∧ Aangesprokene.meeAansprakelijk { bestuurder := false, feitelijkBeleidsbepaler := true } = true ∧
    Aangesprokene.meeAansprakelijk { nietTeWijten := true } = true ∧ Aangesprokene.meeAansprakelijk { nietNalatig := true } = true ∧ Aangesprokene.meeAansprakelijk { nietTeWijten := true, nietNalatig := true } = false ∧ Aangesprokene.meeAansprakelijk { doorRechterAangesteld := true } = false ∧
    art2_138_bedrag 1000 400 none none v k = 600 ∧ art2_138_bedrag 1000 400 (some 500) (some 100) v k = 100 ∧ art2_138_bedrag 1000 400 (some 500) none v k = 500 ∧ art2_138_bedrag 1000 400 (some 9999) (some 9999) v k = 600 ∧ art2_138_bedrag 400 1000 none none v k = 0 ∧
    Matigingsgrond.tijdInFunctie.voorAllen = false ∧ Matigingsgrond.aardErnstOorzakenAfwikkeling.voorAllen = true ∧ art2_138_lid5_staat false = true ∧ art2_138_lid5_staat true = false := by
  simp [Aangesprokene.meeAansprakelijk, art2_9_aansprakelijk, art2_138_bedrag, VerdelingAansprakelijkheid.teVorderen, Matigingsgrond.voorAllen, art2_138_lid5_staat]

/-- Art. 2:138 lid 8: welke gronden de curator naast dit artikel heeft: de overeenkomst met de bestuurder en art. 2:9. -/
@[artikel "2:138" 8]
def art2_138_lid8_ookArt9 (onbehoorlijk ernstigVerwijt nalatig wanprestatie : Bool) : Bool := art2_9_aansprakelijk onbehoorlijk ernstigVerwijt nalatig || wanprestatie

/-- **Fouten van langer dan drie jaar voor het faillissement tellen hier niet**, ook niet als zij de oorzaak waren. Art.
2:9 kan de curator dan nog wel gebruiken (lid 8). Zonder bewijs van de oorzaak is kennelijk wanbestuur niet genoeg. -/
theorem art2_138_drieJaar : let f := Datum.nr ⟨2026, 9, 1⟩; let oud := Datum.nr ⟨2023, 8, 31⟩
    let b (dag : Option Dag) (oorzaak : Option Bool) : Bestuursbeleid := { failliet := f, kennelijkOnbehoorlijk := dag, belangrijkeOorzaak := oorzaak }
    (b (some (oud + 1)) (some true)).aansprakelijk = true ∧ (b (some oud) (some true)).aansprakelijk = false ∧
    art2_138_lid8_ookArt9 (b (some oud) (some true)).kennelijkOnbehoorlijk.isSome true false false = true ∧
    (b (some (f - 1)) none).aansprakelijk = false ∧ (b (some f) (some true)).aansprakelijk = false ∧ (b (some (f - 1)) (some true)).aansprakelijk = true ∧ (b none (some true)).aansprakelijk = false ∧
    art2_138_binnenDrieJaar (f + 1) f = false ∧ art2_138_binnenDrieJaar f f = false ∧ art2_138_binnenDrieJaar (f - 1) f = true := by decide +kernel

/-- Een handeling waarmee een aansprakelijke bestuurder zijn bezit wegmaakte. -/
@[artikel "2:138" 9]
structure Wegmaking where
  onverplicht : Bool := true
  /-- De curator kan daardoor minder op hem verhalen. -/
  verhaalVerminderd : Bool := true
  /-- Aannemelijk dat zij (nagenoeg) geheel met dat doel is verricht. -/
  oogmerkAannemelijk : Bool := true
  /-- Hij kan zijn schuld uit dit artikel niet betalen. -/
  kanNietBetalen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:138 lid 9: de curator kan haar met een buitengerechtelijke verklaring vernietigen; hoever dat reikt, volgt
uit art. 3:45 lid 4. `aansprakelijk`: hij is dat "ingevolge dit artikel" (`Bestuursbeleid.aansprakelijk` en
`Aangesprokene.meeAansprakelijk`). Uitkomst: het bedrag waarvoor zij wegvalt. -/
@[artikel "2:138" 9]
def Wegmaking.vernietigdVoor (w : Wegmaking) (aansprakelijk : Bool) (waarde onverhaalbaar : Nat) : Nat :=
  if aansprakelijk && w.onverplicht && w.verhaalVerminderd && w.oogmerkAannemelijk && w.kanNietBetalen then
    art3_45_omvang waarde onverhaalbaar else 0

/-- Art. 2:138 lid 9, tweede zin: hetzelfde tegenover een derde die het goed daarna kreeg; art. 3:45 lid 5 beschermt hem
als hij te goeder trouw was en betaalde, of voor zover hij aantoont bij het opeisen niet gebaat te zijn. -/
@[artikel "2:138" 9]
def Wegmaking.vernietigdTegenDerde (w : Wegmaking) (aansprakelijk : Bool) (waarde onverhaalbaar : Nat)
    (teGoederTrouw omNiet : Bool) (opgeeistOp : Dag) (aangetoondNietGebaat : Dag → Nat) : Nat :=
  min (w.vernietigdVoor aansprakelijk waarde onverhaalbaar) (waarde - art3_45_derdeHoudt teGoederTrouw omNiet waarde opgeeistOp aangetoondNietGebaat)

/-- **Het huis snel aan je partner verkopen helpt niet**, en anders dan bij de gewone pauliana (art. 3:45) hoeft de
curator dan niets te bewijzen over wat die partner wist. Bij een gift hoeft dat ook volgens art. 3:45 niet. Een derde
die het huis te goeder trouw kocht, houdt het. Wie niet aansprakelijk is, kan met zijn huis doen wat hij wil. -/
theorem art2_138_huisWeg : let f := Datum.nr ⟨2026, 9, 1⟩; let wanbeleid : Bestuursbeleid := { failliet := f, kennelijkOnbehoorlijk := some (f - 1), belangrijkeOorzaak := some true }
    let a (p : Aangesprokene) : Bool := wanbeleid.aansprakelijk && p.meeAansprakelijk
    Wegmaking.vernietigdVoor {} (a {}) 300 200 = 200 ∧ Wegmaking.vernietigdVoor {} (a {}) 300 400 = 300 ∧
    Wegmaking.vernietigdVoor {} (a { nietTeWijten := true, nietNalatig := true }) 300 200 = 0 ∧
    Wegmaking.vernietigdVoor { oogmerkAannemelijk := false } true 300 200 = 0 ∧
    Wegmaking.vernietigdVoor { onverplicht := false } true 300 200 = 0 ∧
    Wegmaking.vernietigdVoor { kanNietBetalen := false } true 300 200 = 0 ∧
    Wegmaking.vernietigdVoor { verhaalVerminderd := false } true 300 200 = 0 ∧
    Benadelingshandeling.vernietigbaar { verrichtOp := f - 1, ingeroepenOp := f } { bewezen := true } {} = false ∧
    Benadelingshandeling.vernietigbaar { verrichtOp := f - 1, ingeroepenOp := f, omNiet := true } { bewezen := true } {} = true ∧
    Wegmaking.vernietigdTegenDerde {} true 300 200 true false f (fun _ => 0) = 0 ∧
    Wegmaking.vernietigdTegenDerde {} true 300 200 true true f (fun _ => 0) = 200 ∧ Wegmaking.vernietigdTegenDerde {} true 300 200 true true f (fun _ => 180) = 120 ∧
    Wegmaking.vernietigdTegenDerde {} true 300 200 false false f (fun _ => 300) = 200 ∧
    art2_138_lid8_ookArt9 true true false false = true ∧ art2_138_lid8_ookArt9 false false false true = true ∧
    art2_138_lid8_ookArt9 false true true false = false := by decide +kernel

/-- Art. 2:138 lid 10: de curator zonder geld kan de minister om een voorschot vragen, met gronden en een schatting van kosten en omvang. Voor een vooronderzoek is goedkeuring van de rechter-commissaris nodig. -/
@[artikel "2:138" 10]
def art2_138_lid10_verzoek (boedelOntoereikend metGronden metSchatting vooronderzoek goedkeuringRechterCommissaris : Bool) : Bool := boedelOntoereikend && metGronden && metSchatting && (!vooronderzoek || goedkeuringRechterCommissaris)

/-- **Een lege boedel hoeft de bestuurder niet te redden**: de minister kan de procedure voorschieten. -/
theorem art2_138_lid10_leeg : art2_138_lid10_verzoek true true true false false = true ∧ art2_138_lid10_verzoek true true true true false = false ∧ art2_138_lid10_verzoek true true true true true = true ∧ art2_138_lid10_verzoek false true true false false = false ∧
    art2_138_lid10_verzoek true true false false false = false ∧ art2_138_lid10_verzoek true false true false false = false := by decide

/-! ## Misleidende cijfers (art. 2:139 en 2:150) -/

/-- Een stuk dat een misleidende voorstelling geeft van de toestand van de nv. -/
@[artikel "2:139", artikel "2:150"]
inductive Misleidendstuk where
  | jaarrekening
  /-- `bekendgemaakt`: "tussentijdse cijfers die de vennootschap bekend heeft gemaakt", en dus geen uitgelekte interne cijfers. -/
  | tussentijdseCijfers (bekendgemaakt : Bool)
  | bestuursverslag
  /-- Bijvoorbeeld een interview. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:139 en 2:150: deze bestuurder of commissaris is tegenover derden hoofdelijk aansprakelijk voor hun schade, tenzij hij bewijst dat het niet aan hem ligt. Commissarissen staan alleen voor de jaarrekening in. -/
@[artikel "2:139", artikel "2:150"]
def Misleidendstuk.aansprakelijk (m : Misleidendstuk) (commissaris bewijstNietTeWijten : Bool) : Bool := !bewijstNietTeWijten && match m with
  | .jaarrekening => true
  | .tussentijdseCijfers bekend => bekend && !commissaris
  | .bestuursverslag => !commissaris
  | .anders => false

/-- **Een belegger die op mooie halfjaarcijfers afging, kan bij de bestuurders terecht en niet bij de commissarissen.** Bij de jaarrekening kan hij beide aanspreken. -/
theorem art2_139_halfjaar (c : Bool) : (Misleidendstuk.tussentijdseCijfers false).aansprakelijk c false = false ∧
    (Misleidendstuk.tussentijdseCijfers true).aansprakelijk false false = true ∧
    (Misleidendstuk.tussentijdseCijfers true).aansprakelijk true false = false ∧
    Misleidendstuk.jaarrekening.aansprakelijk c false = true ∧
    Misleidendstuk.jaarrekening.aansprakelijk c true = false ∧
    Misleidendstuk.bestuursverslag.aansprakelijk true false = false ∧ Misleidendstuk.bestuursverslag.aansprakelijk false false = true ∧ Misleidendstuk.anders.aansprakelijk c false = false := by cases c <;> decide

/-! ## Dezelfde regels bij een vereniging (art. 2:50a) -/

/-- Wat voor vereniging het is, voor de strengere aansprakelijkheid van art. 2:50a lid 2. -/
@[artikel "2:50a" 2]
structure Verenigingskwalificatie where
  /-- a: haar statuten staan in een notariële akte. -/
  statutenInAkte : Bool := false
  /-- a: zij is "aan de heffing van vennootschapsbelasting" onderworpen. -/
  vennootschapsbelasting : Bool := false
  /-- b: de wet verplicht haar tot een verantwoording die "gelijk of gelijkwaardig is aan een jaarrekening". -/
  verplichteVerantwoording : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:50a lid 2: art. 2:138 lid 2 en 2:139 gelden voor deze vereniging. -/
@[artikel "2:50a" 2]
def Verenigingskwalificatie.lid2Geldt (q : Verenigingskwalificatie) : Bool := (q.statutenInAkte && q.vennootschapsbelasting) || q.verplichteVerantwoording

-- Art. 2:50a lid 1: ook art. 2:131 geldt, dus de rechtbank en niet de kantonrechter. Lid 3 onder b: art. 2:9 geldt ook voor commissarissen.
attribute [artikel "2:50a" 1] Bestuurderszaak.bijRechtbank
attribute [artikel "2:50a" 3] art2_9_aansprakelijk

/-- Art. 2:50a lid 1 en 2: deze bestuurder van een failliete vereniging is aansprakelijk voor het tekort. Bij elke
vereniging geldt art. 2:138 lid 1 en 3–10; de curator moet dan bewijzen dat de taak kennelijk onbehoorlijk is vervuld en
aannemelijk maken dat dit een belangrijke oorzaak was. Het vermoeden van art. 2:138 lid 2 bij een slechte administratie geldt alleen voor de verenigingen van lid 2. -/
@[artikel "2:50a" 1, artikel "2:50a" 2]
def art2_50a_aansprakelijkVoorTekort (q : Verenigingskwalificatie) (b : Bestuursbeleid) (a : Aangesprokene) : Bool :=
  a.meeAansprakelijk && if q.lid2Geldt then b.aansprakelijk else b.kennelijkInPeriode && b.belangrijkeOorzaak == some true

/-- Art. 2:50a lid 3 onder a: hetzelfde geldt voor een commissaris, maar dan voor de taakvervulling van de raad
(`toezicht`), niet voor die van het bestuur. `a.bestuurder` betekent hier dat hij commissaris is; ook art. 2:138 lid 7
geldt overeenkomstig. -/
@[artikel "2:50a" 3]
def art2_50a_commissarisVoorTekort (q : Verenigingskwalificatie) (toezicht : Bestuursbeleid) (a : Aangesprokene) : Bool :=
  art2_50a_aansprakelijkVoorTekort q toezicht a

/-- **Een commissaris van een vereniging die wegkeek, betaalt mee aan het tekort; zag de raad wel goed toe, dan betaalt
alleen het bestuur.** Wie feitelijk als commissaris het beleid bepaalde, betaalt ook mee; wie door de ondernemingskamer is
aangesteld, niet. Zonder bewezen slecht toezicht geldt een vermoeden alleen bij een vereniging van lid 2. -/
theorem art2_50a_wegkijken : let f := Datum.nr ⟨2026, 9, 1⟩; let slecht : Bestuursbeleid := { failliet := f, kennelijkOnbehoorlijk := some (f - 1), belangrijkeOorzaak := some true }; let goed : Bestuursbeleid := { failliet := f }
    let verzuim : Bestuursbeleid := { failliet := f, cijfers := [{ plicht := .publicatie (Datum.nr ⟨2024, 12, 31⟩) none none }] }
    art2_50a_commissarisVoorTekort {} slecht {} = true ∧
    art2_50a_commissarisVoorTekort {} slecht { nietTeWijten := true, nietNalatig := true } = false ∧
    art2_50a_commissarisVoorTekort {} slecht { nietTeWijten := true } = true ∧
    art2_50a_commissarisVoorTekort {} slecht { nietNalatig := true } = true ∧
    art2_50a_commissarisVoorTekort {} slecht { doorRechterAangesteld := true } = false ∧
    art2_50a_commissarisVoorTekort {} slecht { bestuurder := false } = false ∧
    art2_50a_commissarisVoorTekort {} slecht { bestuurder := false, feitelijkBeleidsbepaler := true } = true ∧
    art2_50a_aansprakelijkVoorTekort {} slecht {} = true ∧ art2_50a_commissarisVoorTekort {} goed {} = false ∧
    art2_50a_commissarisVoorTekort {} verzuim {} = false ∧
    art2_50a_commissarisVoorTekort { verplichteVerantwoording := true } verzuim {} = true := by decide +kernel

/-- Art. 2:50a lid 2 en 3 onder a: hij staat bij een vereniging van lid 2 tegenover derden in voor misleidende cijfers: een bestuurder volgens art. 2:139, een commissaris volgens art. 2:150. -/
@[artikel "2:50a" 2, artikel "2:50a" 3]
def art2_50a_misleidendeCijfers (q : Verenigingskwalificatie) (m : Misleidendstuk) (commissaris bewijstNietTeWijten : Bool) : Bool := q.lid2Geldt && m.aansprakelijk commissaris bewijstNietTeWijten

/-- **Voor een vereniging die vennootschapsbelasting betaalt, geldt hetzelfde vermoeden als voor een nv** (art. 2:50a): na een publicatieverzuim moet haar bestuur bewijzen dat er iets anders aan de hand was. Voor een sportclub zonder onderneming geldt het niet. -/
theorem art2_50a_vermoeden (b : Bestuursbeleid) (hv : b.verzuim = true) (hn : b.belangrijkeOorzaak = none) :
    art2_50a_aansprakelijkVoorTekort { statutenInAkte := true, vennootschapsbelasting := true } b {} = true ∧ art2_50a_aansprakelijkVoorTekort { verplichteVerantwoording := true } b {} = true ∧
    art2_50a_aansprakelijkVoorTekort { statutenInAkte := true } b {} = false ∧ art2_50a_aansprakelijkVoorTekort { vennootschapsbelasting := true } b {} = false := by
  simp [art2_50a_aansprakelijkVoorTekort, Verenigingskwalificatie.lid2Geldt, Aangesprokene.meeAansprakelijk, art2_9_aansprakelijk, Bestuursbeleid.aansprakelijk, hv, hn]

/-- **Ook de voorzitter van een club zonder notaris betaalt mee als zij door wanbeleid failliet gaat** (art. 2:50a lid 1). Kan hij bewijzen dat het niet aan hem lag en dat hij ingreep, dan niet. Voor misleidende cijfers staat hij alleen in bij een vereniging van lid 2, en
een commissaris daar alleen voor de jaarrekening. -/
theorem art2_50a_kleineClub : let f := Datum.nr ⟨2026, 9, 1⟩; let wanbeleid : Bestuursbeleid := { failliet := f, kennelijkOnbehoorlijk := some (f - 1), belangrijkeOorzaak := some true }; let grootQ : Verenigingskwalificatie := { verplichteVerantwoording := true }
    art2_50a_aansprakelijkVoorTekort {} wanbeleid {} = true ∧
    art2_50a_aansprakelijkVoorTekort {} { wanbeleid with belangrijkeOorzaak := none } {} = false ∧
    art2_50a_aansprakelijkVoorTekort {} { wanbeleid with kennelijkOnbehoorlijk := none } {} = false ∧
    art2_50a_aansprakelijkVoorTekort {} wanbeleid { nietTeWijten := true, nietNalatig := true } = false ∧
    art2_50a_misleidendeCijfers {} .jaarrekening false false = false ∧
    art2_50a_misleidendeCijfers grootQ (.tussentijdseCijfers true) false false = true ∧
    art2_50a_misleidendeCijfers grootQ (.tussentijdseCijfers true) true false = false ∧
    art2_50a_misleidendeCijfers grootQ .jaarrekening true false = true := by decide +kernel

/-! ## Grenzen -/

/-- **Alleen het voorzitterschap zelf telt dubbel**, niet elke functie in een groep, en één voorzitterschap naast een gewone functie is voor een directeur al te veel. -/
theorem art2_142a_groep : let groot : Jaarcijfers := ⟨30000000, 60000000, 300⟩; let f : Toezichtfunctie := {}
    art2_142a_kanCommissaris [groot, groot] [f, f, f, { f with groep := some 1 }] = true ∧ art2_142a_kanCommissaris [groot, groot] [f, f, f, { f with groep := some 1, voorzitter := true }] = false ∧ art2_132a_kanBestuurder [groot, groot] [f, { f with voorzitter := true }] = false := by decide

end Wetgeving.BurgerlijkWetboek
