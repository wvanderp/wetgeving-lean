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

/-- Art. 2:129 lid 5 en 2:140 lid 2: een besluit is genomen naar het juiste richtsnoer: het belang van de vennootschap en haar onderneming, niet dat van één groep. -/
@[artikel "2:129" 5, artikel "2:140" 2]
def richtsnoerGevolgd (gevolgd : Richtsnoer) : Bool := gevolgd == .vennootschapEnOnderneming

/-- Art. 2:129 lid 2 en 2:140 lid 4: deze bestuurder of commissaris kan zoveel stemmen hebben: meer dan één alleen als de statuten hem met naam of functie noemen, en nooit meer dan de anderen samen. -/
@[artikel "2:129" 2, artikel "2:140" 4]
def meervoudigStemrecht (stemmen stemmenAnderen : Nat) (inStatutenAangeduid : Bool) : Bool := (art2_44_en_47_stemmenEnBelet stemmen stemmenAnderen inStatutenAangeduid false false false).1

/-- Een lid van het orgaan bij een besluit. -/
@[artikel "2:129" 6, artikel "2:140" 5]
structure Orgaanlid where
  /-- "een direct of indirect persoonlijk belang … dat tegenstrijdig is met" het belang van de vennootschap. -/
  tegenstrijdigBelang : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:129 lid 6 en 2:140 lid 5: wie besluit. Leden met een tegenstrijdig belang doen niet mee; blijft er niemand over, dan gaat het besluit van het bestuur naar de raad van commissarissen, en van de raad of zonder raad naar de algemene vergadering, tenzij de
statuten iets anders zeggen. Zo ook bij de vereniging (art. 2:44 lid 6 en 2:47 lid 7). -/
@[artikel "2:129" 6, artikel "2:140" 5]
def beslisserBijBelang (bestuursbesluit : Bool) (leden : List Orgaanlid) (raadAanwezig statutenAnders : Bool) : OrgaanVereniging :=
  art2_44_en_47_beslisser bestuursbesluit (leden.any (!·.tegenstrijdigBelang)) raadAanwezig statutenAnders

/-- **Een bestuurder verkoopt zijn eigen pand niet namens de nv aan zichzelf.** Is er nog een ander, dan beslist die alleen; zijn zij allebei betrokken, dan de commissarissen, en zonder commissarissen de aandeelhouders. -/
theorem art2_129_eigenPand (r s : Bool) : beslisserBijBelang true [⟨true⟩, ⟨false⟩] r s = .bestuur ∧ beslisserBijBelang true [⟨true⟩, ⟨true⟩] true s = .raadVanCommissarissen ∧ beslisserBijBelang true [⟨true⟩] false false = .algemeneVergadering ∧
    beslisserBijBelang true [⟨true⟩] false true = .statutairAangewezen ∧ beslisserBijBelang false [⟨true⟩] true false = .algemeneVergadering ∧ beslisserBijBelang false [⟨false⟩] true false = .raadVanCommissarissen := by cases r <;> cases s <;> decide

/-- **De bank kan geen veto over bestuursbesluiten krijgen via de statuten, de commissarissen wel.** Aanwijzingen gaan over de grote lijn, niet over één contract. Een voorzitter kan twee stemmen hebben, maar niet als er maar één ander is. -/
theorem art2_129_veto : (Bestuursbeperking.goedkeuringVan .buitenstaander).toegestaan = false ∧ (Bestuursbeperking.goedkeuringVan .raadVanCommissarissen).toegestaan = true ∧ (Bestuursbeperking.aanwijzingenVan .algemeneVergadering false).toegestaan = false ∧
    (Bestuursbeperking.aanwijzingenVan .algemeneVergadering true).toegestaan = true ∧ (Bestuursbeperking.aanwijzingenVan .buitenstaander true).toegestaan = false ∧ meervoudigStemrecht 2 2 true = true ∧ meervoudigStemrecht 2 1 true = false ∧ meervoudigStemrecht 2 2 false = false ∧
    art2_129_strategieBijBestuur .vergelijkbaarBuitenEU true = true ∧ art2_129_strategieBijBestuur .geen true = false ∧ art2_129_strategieBijBestuur .geen false = true ∧
    richtsnoerGevolgd .aandeelhouder = false ∧ richtsnoerGevolgd .werknemers = false ∧ richtsnoerGevolgd .vennootschapEnOnderneming = true := by decide

/-! ## Vertegenwoordigen (art. 2:130) -/

/-- Wie namens de nv tekent. -/
@[artikel "2:130" 1, artikel "2:130" 2, artikel "2:130" 4]
inductive Ondertekenaar where
  | helBestuur
  | bestuurder
  /-- Een ander aan wie de statuten de bevoegdheid geven, of niet. -/
  | anderVolgensStatuten (toegekend : Bool)
  deriving DecidableEq, Repr

/-- Een beperking van de bevoegdheid van bestuurders. -/
@[artikel "2:130" 2, artikel "2:130" 3]
inductive Tekenbeperking where
  | geen
  /-- Alleen het bestuur en bepaalde bestuurders; deze bestuurder niet. -/
  | bestuurderUitgesloten
  /-- Alleen samen met een ander. `medewerking`: die ander tekende mee. -/
  | samenMetAnder (medewerking : Bool)
  /-- Een grens die de wet niet kent, zoals "tot € 10.000". -/
  | bedragsgrens
  deriving DecidableEq, Repr

/-- Art. 2:130 lid 1–4: is de nv gebonden? De bevoegdheid is onbeperkt en onvoorwaardelijk. Alleen een beperking die de wet toelaat werkt, alleen de nv kan haar inroepen, en tegen een onkundige wederpartij pas als zij is gepubliceerd (art. 2:6). -/
@[artikel "2:130" 1, artikel "2:130" 2, artikel "2:130" 3, artikel "2:130" 4]
def Ondertekenaar.bindt (o : Ondertekenaar) (b : Tekenbeperking) (vennootschapRoeptIn wederpartijWist : Bool) (gepubliceerd : Option Dag) (d : Dag) : Bool :=
  let werkt := vennootschapRoeptIn && art2_6_tegenwerpelijk true wederpartijWist gepubliceerd d
  match o with
  | .helBestuur => true
  | .anderVolgensStatuten t => t
  | .bestuurder => match b with
    | .geen | .bedragsgrens => true
    | .bestuurderUitgesloten => !werkt
    | .samenMetAnder m => m || !werkt

/-- **Een bestuurder die intern maar tot € 10.000 mag tekenen, bindt de nv ook voor een ton**, zelfs als de wederpartij het wist. Een tweehandtekeningenclausule werkt wel, als zij in het handelsregister staat. De wederpartij zelf kan zich er nooit op beroepen. -/
theorem art2_130_tekenen (d : Dag) : Ondertekenaar.bestuurder.bindt .bedragsgrens true true (some d) d = true ∧ Ondertekenaar.bestuurder.bindt (.samenMetAnder false) true false (some d) d = false ∧ Ondertekenaar.bestuurder.bindt (.samenMetAnder false) true false none d = true ∧
    Ondertekenaar.bestuurder.bindt (.samenMetAnder false) true true none d = false ∧ Ondertekenaar.bestuurder.bindt (.samenMetAnder false) false true (some d) d = true ∧ Ondertekenaar.bestuurder.bindt (.samenMetAnder true) true true (some d) d = true ∧
    Ondertekenaar.bestuurder.bindt .bestuurderUitgesloten true false (some d) d = false ∧ Ondertekenaar.helBestuur.bindt .bestuurderUitgesloten true true (some d) d = true ∧ (Ondertekenaar.anderVolgensStatuten false).bindt .geen false false none d = false ∧
    (Ondertekenaar.anderVolgensStatuten true).bindt .geen true true none d = true ∧ Ondertekenaar.bestuurder.bindt .geen true true (some d) d = true := by simp [Ondertekenaar.bindt, art2_6_tegenwerpelijk]

/-- Een zaak tussen de nv en haar bestuurder. -/
@[artikel "2:131"]
inductive Bestuurderszaak where
  /-- Een vordering over de overeenkomst, ook die van art. 2:138. `bedrag`: in eurocent; `none`: onbepaald. -/
  | vordering (bedrag : Option Nat)
  /-- Een verzoek tot ontbinding van de arbeidsovereenkomst (art. 7:671b en 7:671c). -/
  | ontbindingsverzoek
  deriving DecidableEq, Repr

/-- Art. 2:131: de rechtbank van de woonplaats van de nv behandelt de zaak, en niet de kantonrechter: bij een onbepaald bedrag, bij meer dan € 25.000 en bij een ontbindingsverzoek. -/
@[artikel "2:131"]
def Bestuurderszaak.bijRechtbank : Bestuurderszaak → Bool
  | .vordering b => b.all (2500000 < ·)
  | .ontbindingsverzoek => true

/-- **Een ontslagen bestuurder gaat niet naar de kantonrechter**, ook niet voor zijn arbeidscontract. Alleen een kleine vordering tot en met € 25.000 valt buiten de regel. -/
theorem art2_131_kanton : (Bestuurderszaak.vordering (some 2500000)).bijRechtbank = false ∧ (Bestuurderszaak.vordering (some 2500001)).bijRechtbank = true ∧ (Bestuurderszaak.vordering none).bijRechtbank = true ∧ Bestuurderszaak.ontbindingsverzoek.bijRechtbank = true := by decide

/-! ## Benoemen, schorsen en ontslaan (art. 2:132–2:134) -/

/-- Art. 2:132 lid 1, 2:142 lid 1 en 2:162: wie een bestuurder benoemt. `none`: bij de oprichting, in de akte. -/
@[artikel "2:132" 1]
def art2_132_benoemer (bijOprichting structuurregimeMetArt162 : Bool) : Option Vennootschapsorgaan := if bijOprichting then none else if structuurregimeMetArt162 then some .raadVanCommissarissen else some .algemeneVergadering

/-- Art. 2:132 lid 1, tweede zin: het benoemingsbesluit is volledig: bij één bestuur zegt de algemene vergadering of iemand uitvoerend of niet uitvoerend wordt. -/
@[artikel "2:132" 1]
def art2_132_soortBepaald (takenVerdeeld : Bool) (uitvoerend : Option Bool) : Bool := !takenVerdeeld || uitvoerend.isSome

/-- Art. 2:132 lid 2 en 2:142 lid 1: de kandidaat is benoembaar: hij voldoet aan de eisen uit de statuten, of de vergadering zet ze opzij met twee derde van de stemmen die meer dan de helft van het kapitaal vertegenwoordigen. -/
@[artikel "2:132" 2, artikel "2:142" 1]
def voldoetAanKwaliteitseis (voldoet : Bool) (terzijde : Stemming) : Bool := voldoet || terzijde.doorbreekt

/-- Art. 2:132 lid 3: de bestuurder heeft een arbeidsovereenkomst: nooit bij een nv die in ruime zin is genoteerd. `kenmerken`: aan art. 7:610 is voldaan. -/
@[artikel "2:132" 3]
def art2_132_arbeidsovereenkomst (kenmerken : Bool) (n : Notering) : Bool := kenmerken && !n.ruim

/-- Art. 2:133 lid 1–3: de benoeming uit een voordracht. Uitkomst voor de kandidaat van de voordracht: benoemd of niet. `besluit`: de stemming over de voordracht. Bij één kandidaat is elk besluit een benoeming, tenzij de vergadering het bindende karakter wegneemt. -/
@[artikel "2:133" 1, artikel "2:133" 2, artikel "2:133" 3]
def art2_133_benoemd (bindendInStatuten : Bool) (kandidatenPerPlaats : Nat) (besluit doorbreking : Stemming) : Bool :=
  if bindendInStatuten && !doorbreking.doorbreekt then kandidatenPerPlaats == 1 || besluit.volstrekt else besluit.volstrekt

/-- Art. 2:133 lid 4: bij benoeming door de raad van commissarissen gelden de regels over een bindende voordracht niet; art. 2:162 verbiedt haar dan. -/
@[artikel "2:133" 4]
def art2_133_lid4_voordrachtsregels (benoemer : Option Vennootschapsorgaan) : Bool := benoemer == some .algemeneVergadering

/-- **Staat er één naam op de lijst, dan is die persoon gekozen, ook als de helft tegen is**, behalve als twee derde van de stemmen met meer dan de helft van het kapitaal de lijst opzij zet. -/
theorem art2_133_eenNaam : let tegen : Stemming := { voor := 1, uitgebracht := 10, geplaatst := 100 }; let weg : Stemming := { voor := 2, uitgebracht := 3, kapitaalVoor := 51, geplaatst := 100 }
    art2_133_benoemd true 1 tegen tegen = true ∧ art2_133_benoemd true 1 tegen weg = false ∧ art2_133_benoemd true 2 tegen tegen = false ∧ art2_133_benoemd true 1 tegen { weg with kapitaalVoor := 50 } = true ∧ art2_133_benoemd false 1 tegen tegen = false ∧
    art2_133_benoemd true 2 { tegen with voor := 6 } tegen = true ∧ voldoetAanKwaliteitseis false weg = true ∧ voldoetAanKwaliteitseis false tegen = false ∧ voldoetAanKwaliteitseis true tegen = true ∧
    art2_133_lid4_voordrachtsregels (art2_132_benoemer false true) = false ∧ art2_133_lid4_voordrachtsregels (art2_132_benoemer false false) = true ∧ art2_132_benoemer true true = none ∧ art2_132_soortBepaald true none = false ∧ art2_132_soortBepaald true (some false) = true ∧ art2_132_soortBepaald false none = true ∧
    art2_132_arbeidsovereenkomst true .gereglementeerdeMarkt = false ∧ art2_132_arbeidsovereenkomst true .geen = true ∧ art2_132_arbeidsovereenkomst false .geen = false := by decide

/-- Een toezichtfunctie die iemand al heeft (art. 2:132a en 2:142a). -/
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
  deriving DecidableEq, Repr

/-- De functies die meetellen. -/
@[artikel "2:132a" 2, artikel "2:142a" 2]
def telbareFuncties (fs : List Toezichtfunctie) : List Toezichtfunctie := fs.filter fun f => f.bijGroteRechtspersoon && !f.tijdelijkDoorOndernemingskamer

/-- Het aantal functies, waarbij functies binnen een groep samen een zijn. `dubbel`: een voorzitterschap telt voor twee (art. 2:142a lid 1). -/
@[artikel "2:132a" 2, artikel "2:142a" 1, artikel "2:142a" 2]
def functiegewicht (dubbel : Bool) (fs : List Toezichtfunctie) : Nat :=
  let t := telbareFuncties fs
  let gewicht (v : Bool) : Nat := if dubbel && v then 2 else 1
  ((t.filter (·.groep.isNone)).map fun f => gewicht f.voorzitter).sum + ((t.filterMap (·.groep)).eraseDups.map fun g => gewicht (t.any fun f => f.groep == some g && f.voorzitter)).sum

/-- Art. 2:132a lid 1, 2:142a lid 1 en 2:166 lid 1: een grote vennootschap: twee balansdata achter elkaar niet binnen de grenzen van art. 2:397, en daarna niet twee keer achter elkaar wel. `jaren`: de cijfers per balansdatum, het oudste vooraan. -/
@[artikel "2:132a" 1, artikel "2:142a" 1, artikel "2:166" 1]
def grootVoorLimiet (jaren : List Jaarcijfers) : Bool := tweeJaarOpRij false (jaren.map fun j => !j.hooguitMiddelgroot)

/-- Art. 2:132a lid 1: hij kan (uitvoerend) bestuurder van een grote nv worden: hij heeft hooguit twee toezichtfuncties en is nergens voorzitter. -/
@[artikel "2:132a" 1, artikel "2:132a" 2]
def art2_132a_kanBestuurder (jaren : List Jaarcijfers) (fs : List Toezichtfunctie) : Bool := !grootVoorLimiet jaren || (decide (functiegewicht false fs ≤ 2) && !(telbareFuncties fs).any (·.voorzitter))

/-- Art. 2:142a lid 1: hij kan commissaris of niet uitvoerende bestuurder van een grote nv worden: hij heeft minder dan vijf andere functies, met een voorzitterschap als twee. -/
@[artikel "2:142a" 1, artikel "2:142a" 2]
def art2_142a_kanCommissaris (jaren : List Jaarcijfers) (fs : List Toezichtfunctie) : Bool := !grootVoorLimiet jaren || decide (functiegewicht true fs < 5)

vereist Pensioenwet art "106a" voor telbareFuncties omdat "art. 2:132a en 2:142a lid 2 onder f: de telling bij pensioenfondsen"
vereist WetVerplichteBeroepspensioenregeling art "110ca" voor telbareFuncties omdat "art. 2:132a en 2:142a lid 2 onder f: de telling bij beroepspensioenfondsen"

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
helft" is als vijftig ingevuld. -/
@[artikel "2:134" 2, artikel "2:144" 2]
def ontslagdrempelToegestaan (stemmenNoemer stemmenTeller kapitaalNoemer kapitaalTeller : Nat) : Bool := decide (3 * stemmenTeller ≤ 2 * stemmenNoemer ∧ 2 * kapitaalTeller ≤ kapitaalNoemer)

/-- Art. 2:134 lid 3 en 2:144 lid 2: de rechter kan de arbeidsovereenkomst van een ontslagen bestuurder niet laten herstellen. -/
@[artikel "2:134" 3, artikel "2:144" 2]
def herstelArbeidsovereenkomstMogelijk (vennootschapsrechtelijkBestuurder : Bool) : Bool := !vennootschapsrechtelijkBestuurder

/-- Art. 2:134 lid 4 en 2:142 lid 4: de regeling voor als er tijdelijk niemand is: verplicht voor het geval dat allen ontbreken, vrij voor het geval van enkelen. Wie invalt, geldt voor die daden als bestuurder of commissaris. Uitkomst: (statuten in orde, invaller telt
als lid). Zo ook art. 2:44 lid 5 en 2:47 lid 5. -/
@[artikel "2:134" 4, artikel "2:142" 4]
def beletregeling (geregeldVoorAllen handeltVolgensRegeling : Bool) : Bool × Bool := (art2_44_en_47_stemmenEnBelet 1 1 false true geregeldVoorAllen handeltVolgensRegeling).2

/-- **Een bestuurder kan altijd weg, en niet via de rechter terug.** De statuten mogen de drempel niet hoger leggen dan twee derde. Het bestuur kan een uitvoerende collega schorsen, niet ontslaan. Statuten zonder invalregeling voldoen niet. -/
theorem art2_134_weg : art2_134_mag .algemeneVergadering .algemeneVergadering true false false = true ∧ art2_134_mag .raadVanCommissarissen .algemeneVergadering true false false = false ∧ art2_134_mag .bestuur .algemeneVergadering false true true = true ∧
    art2_134_mag .bestuur .algemeneVergadering true true true = false ∧ art2_134_mag .bestuur .algemeneVergadering false true false = false ∧ art2_134_mag .raadVanCommissarissen .algemeneVergadering false true true = false ∧
    ontslagdrempelToegestaan 3 2 2 1 = true ∧ ontslagdrempelToegestaan 4 3 2 1 = false ∧ ontslagdrempelToegestaan 3 2 3 2 = false ∧
    herstelArbeidsovereenkomstMogelijk true = false ∧ herstelArbeidsovereenkomstMogelijk false = true ∧ beletregeling false true = (false, false) ∧ beletregeling true true = (true, true) ∧ beletregeling true false = (true, false) := by decide

/-! ## Faillissement aanvragen en zaken met jezelf (art. 2:136 en 2:137) -/

/-- Art. 2:136: het bestuur mag het faillissement aanvragen: met opdracht van de algemene vergadering, of als de statuten het toestaan. -/
@[artikel "2:136"]
def art2_136_magAangifte (opdrachtVergadering statutenLatenToe : Bool) : Bool := opdrachtVergadering || statutenLatenToe

/-- Een rechtshandeling tussen de nv en haar enige aandeelhouder. -/
@[artikel "2:137" 1, artikel "2:137" 2]
structure Zelfhandeling where
  /-- Alle aandelen; die van de nv en haar dochters tellen niet mee. -/
  bezit : List Aandelenbezit
  /-- De nv werd vertegenwoordigd door deze aandeelhouder of zijn partner in de gemeenschap. -/
  doorAandeelhouder : Bool := true
  schriftelijk : Bool := false
  /-- Lid 2: onder de afgesproken voorwaarden een gewone bedrijfshandeling. -/
  gewoneBedrijfsuitoefening : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:137: hoe de handeling ervoor staat: zonder geschrift is zij vernietigbaar ten behoeve van de nv. -/
@[artikel "2:137" 1, artikel "2:137" 2]
def Zelfhandeling.geldigheid (z : Zelfhandeling) : Geldigheid := if eenAandeelhouder z.bezit && z.doorAandeelhouder && !z.schriftelijk && !z.gewoneBedrijfsuitoefening then .vernietigbaar else .geldig

/-- **Wie als enige eigenaar zijn auto aan zijn eigen nv verkoopt, moet dat op papier zetten.** Anders kan de curator de koop ongedaan maken. Een krant kopen in de eigen kiosk hoeft niet zwart op wit. -/
theorem art2_137_auto : let a : Aandelenbezit := { houder := 1, aandelen := 100 }
    Zelfhandeling.geldigheid { bezit := [a] } = .vernietigbaar ∧ Zelfhandeling.geldigheid { bezit := [a], schriftelijk := true } = .geldig ∧ Zelfhandeling.geldigheid { bezit := [a], gewoneBedrijfsuitoefening := true } = .geldig ∧
    Zelfhandeling.geldigheid { bezit := [a, { houder := 2, aandelen := 1 }] } = .geldig ∧ Zelfhandeling.geldigheid { bezit := [a], doorAandeelhouder := false } = .geldig ∧
    Zelfhandeling.geldigheid { bezit := [{ a with gemeenschap := some 3 }, { houder := 2, aandelen := 50, gemeenschap := some 3 }] } = .vernietigbaar ∧
    art2_136_magAangifte false false = false ∧ art2_136_magAangifte true false = true ∧ art2_136_magAangifte false true = true := by decide

/-! ## Aansprakelijk bij faillissement (art. 2:138) -/

/-- Het bestuur van een failliete nv. -/
@[artikel "2:138" 1, artikel "2:138" 2]
structure Bestuursbeleid where
  /-- "kennelijk onbehoorlijk" vervuld (bewezen). -/
  kennelijkOnbehoorlijk : Bool := false
  /-- Aannemelijk dat dit een belangrijke oorzaak van het faillissement is; `some false`: het tegendeel is aannemelijk; `none`: niets. -/
  belangrijkeOorzaak : Option Bool := none
  /-- De administratieplicht van art. 2:10 lid 1 is nageleefd: (naar de eisen, steeds de rechten en verplichtingen kenbaar). -/
  administratie : Bool × Bool := (true, true)
  /-- Het einde van een boekjaar waarvan de jaarrekening moest worden gepubliceerd (art. 2:394 lid 3) en de dag waarop dat gebeurde. -/
  publicatie : Option (Dag × Option Dag) := none
  /-- De nv is volledig aansprakelijk vennoot van een vof of cv die art. 3:15i niet naleefde. -/
  verzuimPersonenvennootschap : Bool := false
  /-- Een verzuim is onbelangrijk, bijvoorbeeld een dag te laat (oordeel). -/
  onbelangrijkVerzuim : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:138 lid 2: het bestuur voldeed niet aan art. 2:10 of 2:394 (of een vof van de nv niet aan art. 3:15i), en dat was geen onbelangrijk verzuim. -/
@[artikel "2:138" 2]
def Bestuursbeleid.verzuim (b : Bestuursbeleid) : Bool :=
  !b.onbelangrijkVerzuim && (!art2_10_administratieNageleefd b.administratie.1 b.administratie.2 || b.publicatie.any (fun (einde, op) => !op.any (· ≤ art2_394_uiterlijk einde none)) || b.verzuimPersonenvennootschap)

/-- Art. 2:138 lid 1 en 2: het bestuur is aansprakelijk voor het tekort. Een verzuim maakt de taakvervulling onbehoorlijk en doet vermoeden dat zij een belangrijke oorzaak is. -/
@[artikel "2:138" 1, artikel "2:138" 2]
def Bestuursbeleid.aansprakelijk (b : Bestuursbeleid) : Bool := (b.kennelijkOnbehoorlijk || b.verzuim) && b.belangrijkeOorzaak.getD b.verzuim

/-- **Wie te laat zijn cijfers publiceert, moet bewijzen dat het faillissement een andere oorzaak had.** Zonder zo'n verzuim moet de curator de oorzaak aannemelijk maken. -/
theorem art2_138_publicatie : let e := Datum.nr ⟨2024, 12, 31⟩
    Bestuursbeleid.aansprakelijk { publicatie := some (e, some (Datum.nr ⟨2026, 1, 1⟩)) } = true ∧ Bestuursbeleid.aansprakelijk { publicatie := some (e, some (Datum.nr ⟨2025, 12, 31⟩)) } = false ∧ Bestuursbeleid.aansprakelijk { publicatie := some (e, none) } = true ∧
    Bestuursbeleid.aansprakelijk { publicatie := some (e, none), belangrijkeOorzaak := some false } = false ∧ Bestuursbeleid.aansprakelijk { publicatie := some (e, none), onbelangrijkVerzuim := true } = false ∧ Bestuursbeleid.aansprakelijk { administratie := (true, false) } = true ∧
    Bestuursbeleid.aansprakelijk { administratie := (false, true) } = true ∧ Bestuursbeleid.aansprakelijk { verzuimPersonenvennootschap := true } = true ∧ Bestuursbeleid.aansprakelijk { kennelijkOnbehoorlijk := true } = false ∧
    Bestuursbeleid.aansprakelijk { kennelijkOnbehoorlijk := true, belangrijkeOorzaak := some true } = true ∧ Bestuursbeleid.aansprakelijk { belangrijkeOorzaak := some true } = false := by decide +kernel

/-- Iemand die de curator aanspreekt. -/
@[artikel "2:138" 3, artikel "2:138" 7]
structure Aangesprokene where
  bestuurder : Bool := true
  /-- Hij bepaalde (mede) het beleid "als ware hij bestuurder". -/
  feitelijkBeleidsbepaler : Bool := false
  /-- Bewindvoerder benoemd door de rechter, of bestuurder aangesteld door de ondernemingskamer (art. 2:356 onder c). -/
  doorRechterAangesteld : Bool := false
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

/-- Art. 2:138 lid 6: het onbehoorlijke bestuur viel in de drie jaar voor het faillissement. -/
@[artikel "2:138" 6]
def art2_138_binnenDrieJaar (gedrag failliet : Dag) : Bool := decide (gedrag ≤ failliet ∧ failliet ≤ Kalender.jarenLater gedrag 3)

/-- **Ook wie niet in het handelsregister stond maar wel de baas speelde, betaalt mee.** Zeggen dat een ander de administratie deed, is niet genoeg: hij moet ook hebben ingegrepen. Kwijting van de aandeelhouders helpt niet tegen de curator. -/
theorem art2_138_schaduwbaas (v : Nat) (k : Bool) : Aangesprokene.meeAansprakelijk {} = true ∧ Aangesprokene.meeAansprakelijk { bestuurder := false } = false ∧ Aangesprokene.meeAansprakelijk { bestuurder := false, feitelijkBeleidsbepaler := true } = true ∧
    Aangesprokene.meeAansprakelijk { nietTeWijten := true } = true ∧ Aangesprokene.meeAansprakelijk { nietNalatig := true } = true ∧ Aangesprokene.meeAansprakelijk { nietTeWijten := true, nietNalatig := true } = false ∧ Aangesprokene.meeAansprakelijk { doorRechterAangesteld := true } = false ∧
    art2_138_bedrag 1000 400 none none v k = 600 ∧ art2_138_bedrag 1000 400 (some 500) (some 100) v k = 100 ∧ art2_138_bedrag 1000 400 (some 500) none v k = 500 ∧ art2_138_bedrag 1000 400 (some 9999) (some 9999) v k = 600 ∧ art2_138_bedrag 400 1000 none none v k = 0 ∧
    Matigingsgrond.tijdInFunctie.voorAllen = false ∧ Matigingsgrond.aardErnstOorzakenAfwikkeling.voorAllen = true ∧ art2_138_lid5_staat false = true ∧ art2_138_lid5_staat true = false := by
  simp [Aangesprokene.meeAansprakelijk, art2_9_aansprakelijk, art2_138_bedrag, VerdelingAansprakelijkheid.teVorderen, Matigingsgrond.voorAllen, art2_138_lid5_staat]

/-- **Fouten van langer dan drie jaar voor het faillissement tellen hier niet**, maar art. 2:9 kan de curator dan nog wel gebruiken (lid 8). -/
theorem art2_138_drieJaar : let f := Datum.nr ⟨2026, 9, 1⟩
    art2_138_binnenDrieJaar (Datum.nr ⟨2023, 9, 1⟩) f = true ∧ art2_138_binnenDrieJaar (Datum.nr ⟨2023, 8, 31⟩) f = false ∧ art2_138_binnenDrieJaar (f + 1) f = false ∧ art2_138_binnenDrieJaar f f = true := by decide +kernel

/-- Art. 2:138 lid 8: welke gronden de curator naast dit artikel heeft: de overeenkomst met de bestuurder en art. 2:9. -/
@[artikel "2:138" 8]
def art2_138_lid8_ookArt9 (onbehoorlijk ernstigVerwijt nalatig wanprestatie : Bool) : Bool := art2_9_aansprakelijk onbehoorlijk ernstigVerwijt nalatig || wanprestatie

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

/-- Art. 2:138 lid 9: de curator kan haar met een buitengerechtelijke verklaring vernietigen; hoever dat reikt, volgt uit art. 3:45 lid 4. Uitkomst: het bedrag waarvoor zij wegvalt. -/
@[artikel "2:138" 9]
def Wegmaking.vernietigdVoor (w : Wegmaking) (waarde onverhaalbaar : Nat) : Nat := if w.onverplicht && w.verhaalVerminderd && w.oogmerkAannemelijk && w.kanNietBetalen then art3_45_omvang waarde onverhaalbaar else 0

/-- **Het huis snel aan je partner geven helpt niet**, en anders dan bij de gewone pauliana (art. 3:45) hoeft de curator niets te bewijzen over wat die partner wist. Een derde die het huis te goeder trouw kocht, houdt het. -/
theorem art2_138_huisWeg : Wegmaking.vernietigdVoor {} 300 200 = 200 ∧ Wegmaking.vernietigdVoor {} 300 400 = 300 ∧ Wegmaking.vernietigdVoor { oogmerkAannemelijk := false } 300 200 = 0 ∧ Wegmaking.vernietigdVoor { onverplicht := false } 300 200 = 0 ∧
    Wegmaking.vernietigdVoor { kanNietBetalen := false } 300 200 = 0 ∧ Wegmaking.vernietigdVoor { verhaalVerminderd := false } 300 200 = 0 ∧ Benadelingshandeling.vernietigbaar {} { bewezen := true } {} = false ∧ art3_45_derdeHoudt true false false = true ∧
    art2_138_lid8_ookArt9 true true false false = true ∧ art2_138_lid8_ookArt9 false false false true = true ∧ art2_138_lid8_ookArt9 false true true false = false := by decide

/-- Art. 2:138 lid 10: de curator zonder geld kan de minister om een voorschot vragen, met gronden en een schatting van kosten en omvang. Voor een vooronderzoek is goedkeuring van de rechter-commissaris nodig. -/
@[artikel "2:138" 10]
def art2_138_lid10_verzoek (boedelOntoereikend metGronden metSchatting vooronderzoek goedkeuringRechterCommissaris : Bool) : Bool := boedelOntoereikend && metGronden && metSchatting && (!vooronderzoek || goedkeuringRechterCommissaris)

/-- **Een lege boedel hoeft de bestuurder niet te redden**: de minister kan de procedure voorschieten. -/
theorem art2_138_lid10_leeg : art2_138_lid10_verzoek true true true false false = true ∧ art2_138_lid10_verzoek true true true true false = false ∧ art2_138_lid10_verzoek true true true true true = true ∧ art2_138_lid10_verzoek false true true false false = false ∧
    art2_138_lid10_verzoek true true false false false = false ∧ art2_138_lid10_verzoek true false true false false = false := by decide

/-- **Voor een vereniging die vennootschapsbelasting betaalt, geldt hetzelfde vermoeden** (art. 2:50a): na een publicatieverzuim moet haar bestuur bewijzen dat er iets anders aan de hand was. Voor een sportclub zonder onderneming geldt het niet. -/
theorem art2_50a_vermoeden (b : Bestuursbeleid) (hv : b.verzuim = true) (hn : b.belangrijkeOorzaak = none) : ((art2_50a_aanvullendeAansprakelijkheid true true false false false false false).1 && b.aansprakelijk) = true ∧
    ((art2_50a_aanvullendeAansprakelijkheid true false false false false false false).1 && b.aansprakelijk) = false := by
  simp [art2_50a_aanvullendeAansprakelijkheid, Bestuursbeleid.aansprakelijk, hv, hn]

/-! ## Misleidende cijfers (art. 2:139 en 2:150) -/

/-- Een stuk dat een misleidende voorstelling geeft van de toestand van de nv. -/
@[artikel "2:139", artikel "2:150"]
inductive Misleidendstuk where
  | jaarrekening | tussentijdseCijfers | bestuursverslag
  /-- Bijvoorbeeld een interview. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:139 en 2:150: deze bestuurder of commissaris is tegenover derden hoofdelijk aansprakelijk voor hun schade, tenzij hij bewijst dat het niet aan hem ligt. Commissarissen staan alleen voor de jaarrekening in. -/
@[artikel "2:139", artikel "2:150"]
def Misleidendstuk.aansprakelijk (m : Misleidendstuk) (commissaris bewijstNietTeWijten : Bool) : Bool := !bewijstNietTeWijten && match m with
  | .jaarrekening => true
  | .tussentijdseCijfers | .bestuursverslag => !commissaris
  | .anders => false

/-- **Een belegger die op mooie halfjaarcijfers afging, kan bij de bestuurders terecht en niet bij de commissarissen.** Bij de jaarrekening kan hij beide aanspreken. -/
theorem art2_139_halfjaar (c : Bool) : Misleidendstuk.tussentijdseCijfers.aansprakelijk false false = true ∧ Misleidendstuk.tussentijdseCijfers.aansprakelijk true false = false ∧ Misleidendstuk.jaarrekening.aansprakelijk c false = true ∧ Misleidendstuk.jaarrekening.aansprakelijk c true = false ∧
    Misleidendstuk.bestuursverslag.aansprakelijk true false = false ∧ Misleidendstuk.bestuursverslag.aansprakelijk false false = true ∧ Misleidendstuk.anders.aansprakelijk c false = false := by cases c <;> decide

/-! ## Grenzen -/

/-- **Alleen het voorzitterschap zelf telt dubbel**, niet elke functie in een groep, en één voorzitterschap naast een gewone functie is voor een directeur al te veel. -/
theorem art2_142a_groep : let groot : Jaarcijfers := ⟨30000000, 60000000, 300⟩; let f : Toezichtfunctie := {}
    art2_142a_kanCommissaris [groot, groot] [f, f, f, { f with groep := some 1 }] = true ∧ art2_142a_kanCommissaris [groot, groot] [f, f, f, { f with groep := some 1, voorzitter := true }] = false ∧ art2_132a_kanBestuurder [groot, groot] [f, { f with voorzitter := true }] = false := by decide

end Wetgeving.BurgerlijkWetboek
