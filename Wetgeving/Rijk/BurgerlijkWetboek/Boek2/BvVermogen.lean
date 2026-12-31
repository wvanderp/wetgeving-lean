import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvOverdracht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvBestuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvInbreng

/-!
# Burgerlijk Wetboek Boek 2, titel 5 afdeling 3: het vermogen van de bv (art. 2:203–2:216)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Handelen voor de oprichting, inbreng, uitgifte, eigen aandelen, kapitaalvermindering, jaarrekening en uitkering. Bedragen zijn hele eurocenten.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Voor de oprichting en inbreng (art. 2:203–2:204b) -/

-- Art. 2:203 luidt als art. 2:93; voor de onzorgvuldige oprichter komt art. 2:248 in de plaats van art. 2:138.
attribute [artikel "2:203" 1, artikel "2:203" 4] Voorhandeling.bindtVennootschap
attribute [artikel "2:203" 2] Voorhandeling.bindtHandelenden
attribute [artikel "2:203" 3] Voorhandeling.schadeDoorHandelenden Voorhandeling.aansprakelijkNaBekrachtiging
attribute [artikel "2:203" 4] Oprichtershandeling.inAkte art2_93_lid4_oprichterAansprakelijk
attribute [artikel "2:204" 1] Akteopname.volstaat

/-- Art. 2:93 lid 4 en 2:203 lid 4, tweede zin: gaat de vennootschap failliet, dan is de oprichter die bij de handelingen in de akte onvoldoende zorgvuldig was, ook
aansprakelijk voor het tekort in de boedel, zoals een bestuurder volgens art. 2:138 (nv) of 2:248 (bv). `beleid`: de taakvervulling en de oorzaak van
het faillissement; `wie`: zijn verweer; of hij ook bestuurder is, of dat later door de rechter werd, doet er niet toe. De regel staat hier omdat zij voor nv en bv geldt en met het bestand over het bestuur rekent. -/
@[artikel "2:93" 4, artikel "2:203" 4]
def art2_93_lid4_boedeltekort (h : Oprichtershandeling) (onvoldoendeZorgvuldig : Bool) (beleid : Bestuursbeleid) (wie : Aangesprokene) : Bool :=
  h.inAkte && onvoldoendeZorgvuldig && beleid.aansprakelijk && ({ wie with bestuurder := true, doorRechterAangesteld := false } : Aangesprokene).meeAansprakelijk

/-- **Een oprichter die slordig stortingen aanvaardt, kan bij een faillissement voor het hele tekort opdraaien**, niet alleen voor de schade van de
vennootschap zelf (art. 2:9). Wie zorgvuldig was, of een pand huurde, niet op deze grond. -/
theorem art2_93_boedeltekort : let f := Datum.nr ⟨2026, 9, 1⟩
    let slecht : Bestuursbeleid := { failliet := f, kennelijkOnbehoorlijk := some (f - 100), belangrijkeOorzaak := some true }
    art2_93_lid4_boedeltekort .stortingAanvaarden true slecht {} = true ∧ art2_93_lid4_boedeltekort .stortingAanvaarden false slecht {} = false ∧
    art2_93_lid4_boedeltekort .anders true slecht {} = false ∧
    art2_93_lid4_boedeltekort .stortingAanvaarden true { slecht with belangrijkeOorzaak := none } {} = false ∧
    art2_93_lid4_boedeltekort .stortingAanvaarden true { slecht with kennelijkOnbehoorlijk := some (Datum.nr ⟨2023, 8, 31⟩) } {} = false ∧
    art2_93_lid4_boedeltekort .stortingAanvaarden true slecht { bestuurder := false } = true ∧ art2_93_lid4_boedeltekort .stortingAanvaarden true slecht { doorRechterAangesteld := true } = true ∧ art2_93_lid4_boedeltekort .stortingAanvaarden true slecht { nietTeWijten := true, nietNalatig := true } = false := by decide +kernel

/-- Art. 2:204 lid 1: de afspraak moet in haar geheel in de akte van oprichting of in een aangehecht stuk. Een bv geeft geen aandelen uit aan het publiek; die grond van art. 2:94 lid 1 ontbreekt. -/
@[artikel "2:204" 1]
def Oprichtingsafspraak.moetInAkteBv : Oprichtingsafspraak → Bool
  | .bijzondereVerplichting | .voordeelOprichter | .inbrengInNatura => true
  | _ => false

/-- Art. 2:204: de bv kan rechten en verplichtingen uit de afspraak krijgen: bij de oprichting als zij in haar geheel in de akte of een aangehecht stuk staat, daarna met voorafgaande goedkeuring van de algemene vergadering of als de statuten het bestuur uitdrukkelijk bevoegd maken. -/
@[artikel "2:204" 1, artikel "2:204" 2]
def Oprichtingsafspraak.werktBv (a : Oprichtingsafspraak) (naOprichting : Bool) (opname : Akteopname) (goedgekeurdVooraf statutenGevenBevoegdheid : Bool) : Bool :=
  !a.moetInAkteBv || a.werkt naOprichting opname goedgekeurdVooraf statutenGevenBevoegdheid

/-- **Ook bij een bv telt een geheime bonus voor de oprichter niet**, en wie huurt voor een bv die er nog niet is, is zelf huurder. Gaat de bv binnen een jaar failliet, dan moet hij bewijzen dat hij het niet kon weten. -/
theorem art2_204_geheim (g s : Bool) : Oprichtingsafspraak.voordeelOprichter.werktBv false .niet true true = false ∧ Oprichtingsafspraak.voordeelOprichter.werktBv false (.inAkte true) g s = true ∧ Oprichtingsafspraak.bijzondereVerplichting.werktBv true (.inAkte true) false false = false ∧
    Oprichtingsafspraak.inbrengInNatura.werktBv true .niet false true = true ∧ Oprichtingsafspraak.inbrengInNatura.werktBv true .niet true false = true ∧ Oprichtingsafspraak.inbrengInNatura.werktBv true (.inAkte true) false false = false ∧
    Oprichtingsafspraak.andereVoorwaardenDanPubliek.werktBv false .niet g s = true ∧ Oprichtingsafspraak.andereVoorwaardenDanPubliek.werkt false .niet g s = false ∧
    Voorhandeling.bindtHandelenden {} = true ∧ Voorhandeling.bindtVennootschap { bekrachtigd := true } = true ∧ Voorhandeling.bindtVennootschap { opname := .inAkte true } = false ∧ Oprichtershandeling.bijzondereHandeling.inAkte = true ∧
    Voorhandeling.bindtVennootschap { handeling := .bijzondereHandeling, bekrachtigd := true } = false ∧ Voorhandeling.bindtHandelenden { handeling := .bijzondereHandeling, bekrachtigd := true } = true ∧ Oprichtingsafspraak.voordeelOprichter.werktBv false (.aangehecht true true false) g s = false ∧
    Voorhandeling.schadeDoorHandelenden { bekrachtigd := true } false none (Datum.nr ⟨2026, 3, 1⟩) (some (Datum.nr ⟨2027, 3, 1⟩)) = true ∧ art2_93_lid4_oprichterAansprakelijk .stortingAanvaarden true true false = true := by
  cases g <;> cases s <;> decide +kernel

/-- De beschrijving van een inbreng in natura in een bv. -/
@[artikel "2:204a" 1, artikel "2:204a" 2, artikel "2:204b" 1, artikel "2:204b" 2]
structure InbrengbeschrijvingBv where
  peildag : Dag
  /-- De waarde en de waarderingsmethoden staan erin. -/
  waardeEnMethoden : Bool := true
  /-- Door alle oprichters, of na de oprichting alle bestuurders. -/
  doorAllenOndertekend : Bool := true
  redenGemeld : Bool := false
  terInzage : Bool := true
  /-- Voor de inbreng is bekend dat de waarde na de peildag aanzienlijk is gedaald; `some b`: er is al dan niet een nieuwe beschrijving. Blijkt het pas na de inbreng, dan `none`. -/
  gedaald : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:204a en 2:204b: de beschrijving voldoet. De peildag ligt niet eerder dan zes maanden voor `ijkdag`: de oprichting, of later de dag waarop de aandelen worden genomen of de bijstorting ingaat. Een bovengrens geeft de tekst niet, en de beschrijving hoort hier niet aan de akte, zoals bij de nv (art. 2:94a lid 1). Een accountant is niet nodig. -/
@[artikel "2:204a" 1, artikel "2:204a" 2, artikel "2:204b" 1, artikel "2:204b" 2]
def InbrengbeschrijvingBv.voldoet (i : InbrengbeschrijvingBv) (bijOprichting : Bool) (ijkdag : Dag) : Bool :=
  i.waardeEnMethoden && decide (maandenEerder ijkdag 6 ≤ i.peildag) && (i.doorAllenOndertekend || (!bijOprichting && i.redenGemeld)) && i.terInzage && i.gedaald.getD true

-- Art. 2:204b lid 3: dezelfde uitzondering bij een openbaar bod als art. 2:94b lid 8, met dezelfde ruime kring van beurzen.
attribute [artikel "2:204b" 3] art2_94b_lid8_openbaarBod art2_94b_lid8_onderArtikel

/-- **Een oude auto inbrengen in een bv kan zonder accountant, in een nv niet.** De oprichters schrijven zelf op wat hij waard is; is dat te hoog, dan houdt niemand hen vooraf tegen. De beschrijving mag wel geen half jaar oud zijn. -/
theorem art2_204a_oudeAuto : let o := Datum.nr ⟨2026, 9, 1⟩; let i : InbrengbeschrijvingBv := { peildag := Datum.nr ⟨2026, 3, 1⟩ }
    i.voldoet true o = true ∧ Inbrengbeschrijving.voldoet { peildag := Datum.nr ⟨2026, 3, 1⟩ } true o 1 = false ∧ ({ i with peildag := Datum.nr ⟨2026, 2, 28⟩ } : InbrengbeschrijvingBv).voldoet true o = false ∧ ({ i with waardeEnMethoden := false } : InbrengbeschrijvingBv).voldoet true o = false ∧
    ({ i with doorAllenOndertekend := false, redenGemeld := true } : InbrengbeschrijvingBv).voldoet true o = false ∧ ({ i with doorAllenOndertekend := false, redenGemeld := true } : InbrengbeschrijvingBv).voldoet false o = true ∧ ({ i with doorAllenOndertekend := false } : InbrengbeschrijvingBv).voldoet false o = false ∧
    ({ i with peildag := o + 1 } : InbrengbeschrijvingBv).voldoet true o = true ∧ InbrengbeschrijvingBv.voldoet { peildag := Datum.nr ⟨2026, 2, 28⟩ } true (Datum.nr ⟨2026, 8, 31⟩) = true ∧
    ({ i with gedaald := some false } : InbrengbeschrijvingBv).voldoet true o = false ∧ ({ i with gedaald := some true } : InbrengbeschrijvingBv).voldoet true o = true ∧ ({ i with terInzage := false } : InbrengbeschrijvingBv).voldoet true o = false ∧
    art2_94b_lid8_openbaarBod true true .multilateraleHandelsfaciliteit = true ∧ art2_94b_lid8_openbaarBod true true .geen = false := by decide +kernel

/-! ## Aandelen uitgeven (art. 2:205–2:206a) -/

/-- Art. 2:205: "De vennootschap kan geen eigen aandelen nemen." Het aandeel wordt dan niet genomen. -/
@[artikel "2:205"]
def Nemer.kanNemenBv : Nemer → Bool
  | .vennootschap _ => false
  | _ => true

-- Art. 2:207b: een ander die in eigen naam voor rekening van de bv aandelen of certificaten neemt of van iemand verkrijgt (hier allebei `stroman`), wordt geacht dat voor eigen rekening te doen, zoals art. 2:95 lid 3 voor het nemen bij een nv zegt.
attribute [artikel "2:207b"] Nemer.gevolg

/-- **Neemt een nv eigen aandelen, dan zijn die van haar bestuurders; een bv kan ze gewoon niet nemen.** Een stroman zit in beide gevallen zelf aan de aandelen vast. -/
theorem art2_205_kanNiet (b : Bool) : (Nemer.vennootschap b).kanNemenBv = false ∧ (Nemer.vennootschap false).gevolg = .bestuurders ∧ Nemer.stroman.kanNemenBv = true ∧ Nemer.stroman.gevolg = .nemerZelf ∧ Nemer.ander.kanNemenBv = true := by cases b <;> decide

/-- Wie in een bv over uitgifte gaat. -/
@[artikel "2:206" 1]
structure UitgiftebevoegdheidBv where
  /-- De statuten wijzen een ander orgaan aan. -/
  statutair : Option Vennootschapsorgaan := none
  /-- De algemene vergadering droeg haar bevoegdheid over, en herriep dat al dan niet. -/
  overgedragen : Option (Vennootschapsorgaan × Bool) := none
  deriving DecidableEq, Repr

/-- Art. 2:206 lid 1: dit orgaan is het bevoegde: het orgaan uit de statuten, het orgaan aan wie de vergadering haar bevoegdheid overdroeg, of zijzelf. Een termijn of maximum kent de bv niet. -/
@[artikel "2:206" 1]
def UitgiftebevoegdheidBv.bevoegd (u : UitgiftebevoegdheidBv) : Vennootschapsorgaan :=
  match u.statutair.filter (·.orgaan) with
  | some o => o
  | none => match u.overgedragen with
    | some (o, herroepen) => if o.orgaan && !herroepen then o else .algemeneVergadering
    | none => .algemeneVergadering

-- Art. 2:206 lid 2 en 2:206a lid 6: ook opties vallen onder de regels, het uitoefenen ervan niet. Een beleggingsmaatschappij met veranderlijk kapitaal is altijd een nv.
attribute [artikel "2:206" 2, artikel "2:206a" 6] Uitgiftesoort.regelsGelden

/-- **Het bestuur van een bv kan voorgoed en zonder maximum aandelen mogen uitgeven, dat van een nv hooguit vijf jaar.** De vergadering kan haar eigen overdracht wel altijd terugdraaien. -/
theorem art2_206_voorgoed : UitgiftebevoegdheidBv.bevoegd {} = .algemeneVergadering ∧ UitgiftebevoegdheidBv.bevoegd { statutair := some .bestuur } = .bestuur ∧ UitgiftebevoegdheidBv.bevoegd { overgedragen := some (.bestuur, false) } = .bestuur ∧
    UitgiftebevoegdheidBv.bevoegd { overgedragen := some (.bestuur, true) } = .algemeneVergadering ∧ UitgiftebevoegdheidBv.bevoegd { statutair := some .buitenstaander } = .algemeneVergadering ∧ UitgiftebevoegdheidBv.bevoegd { overgedragen := some (.buitenstaander, false) } = .algemeneVergadering ∧
    Aanwijzing.geldt { orgaan := .bestuur, vanaf := 0, jaren := 6, maximum := none } 0 = false ∧ Uitgiftesoort.optieVerlenen.regelsGelden none = true ∧ Uitgiftesoort.optieUitoefenen.regelsGelden none = false := by decide +kernel

/-- Waarom een aandeel in een bv geen voorkeursrecht geeft, en er ook geen voor zulke aandelen is (art. 2:206a lid 2 en 3). -/
@[artikel "2:206a" 2, artikel "2:206a" 3]
structure Aandeelkenmerk where
  /-- a: geen recht op winst of reserves, of niet of nauwelijks boven een percentage van het nominale bedrag. -/
  beperktInWinst : Bool := false
  /-- b: niet of nauwelijks boven het nominale bedrag in het overschot na vereffening. -/
  beperktInOverschot : Bool := false
  /-- c: stemrechtloos volgens art. 2:228 lid 5. -/
  stemrechtloos : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:206a lid 2: het aandeel hoort tot de soorten onder a, b en c. -/
@[artikel "2:206a" 2, artikel "2:206a" 3]
def Aandeelkenmerk.beperkt (k : Aandeelkenmerk) : Bool := k.beperktInWinst || k.beperktInOverschot || k.stemrechtloos

/-- Art. 2:206a lid 1–3: hoeveel nieuwe aandelen elke houder mag nemen. De verdeling is die van art. 2:96a, met twee verschillen: ook bij inbreng in natura is er een voorkeursrecht, en de statuten kunnen het recht helemaal wegnemen (lid 1, "Voor zover de statuten niet anders bepalen"). Van lid 2 en van lid 3 kunnen zij elk apart afwijken. `beperktTot`: het
besluit van lid 1, laatste zin; `some 0`: uitgesloten. `soort`: wie een eerder verkregen optie uitoefent, krijgt zijn aandelen zonder dat de anderen voorgaan (lid 6); bij het verlenen van de optie hadden zij dat recht wel. -/
@[artikel "2:206a" 1, artikel "2:206a" 2, artikel "2:206a" 3, artikel "2:206a" 6]
def art2_206a_rechten (aantal : Nat) (nieuw : Aandeelkenmerk) (aanWerknemers ruimerVoorBeperkten ruimerOpBeperkteSoort statutenNemenWeg : Bool) (beperktTot : Option Nat) (houders : List (Nat × Aandeelkenmerk)) (soort : Uitgiftesoort := .aandelen) : List Nat :=
  ({ aantal, soort, aanWerknemers, ruimerVoorBeperkten, ruimerOpBeperkteSoort, beperkteSoort := nieuw.beperkt, beperktTot := if statutenNemenWeg then some 0 else beperktTot } : Voorkeursuitgifte).rechten (houders.map fun (b, k) => ⟨b, k.beperkt⟩)

/-- **Komt er in een bv een partner bij die een bedrijf inbrengt, dan mogen de oude aandeelhouders eerst; bij een nv niet.** Wie geen stem heeft, heeft geen voorkeursrecht, tenzij de statuten het geven. -/
theorem art2_206a_inbreng : let k : Aandeelkenmerk := {}; let z : Aandeelkenmerk := { stemrechtloos := true }
    art2_206a_rechten 100 k false false false false none [(30, k), (70, k)] = [30, 70] ∧ ({ aantal := 100, inNatura := true } : Voorkeursuitgifte).rechten [{ bedrag := 30 }, { bedrag := 70 }] = [0, 0] ∧ art2_206a_rechten 100 k false false false false none [(50, k), (50, z)] = [100, 0] ∧
    art2_206a_rechten 100 k false true true false none [(50, k), (50, z)] = [50, 50] ∧ art2_206a_rechten 100 z false false false false none [(50, k)] = [0] ∧ art2_206a_rechten 100 { beperktInWinst := true } false false false false none [(50, k)] = [0] ∧ art2_206a_rechten 100 { beperktInOverschot := true } false false false false none [(50, k)] = [0] ∧
    art2_206a_rechten 100 z false true true false none [(50, k)] = [100] ∧ art2_206a_rechten 100 k true true true false none [(50, k)] = [0] ∧ art2_206a_rechten 100 k false false false true none [(50, k)] = [0] ∧ art2_206a_rechten 100 k false false false false (some 0) [(50, k)] = [0] ∧
    art2_206a_rechten 100 k false true false false none [(50, k), (50, z)] = [50, 50] ∧ art2_206a_rechten 100 z false true false false none [(50, k)] = [0] ∧ art2_206a_rechten 100 z false false true false none [(50, k), (50, z)] = [100, 0] ∧
    art2_206a_rechten 100 k false false false false (some 40) [(50, k), (50, k)] = [20, 20] ∧
    art2_206a_rechten 100 k false false false false none [(30, k), (70, k)] .optieUitoefenen = [0, 0] ∧ art2_206a_rechten 100 k false false false false none [(30, k), (70, k)] .optieVerlenen = [30, 70] := by decide

/-- Art. 2:206a lid 1, laatste zin: de vergadering beperkte of sloot het voorkeursrecht geldig uit: "telkens voor een enkele uitgifte" en met een gewone meerderheid, "voor zover de statuten niet anders bepalen". `statutenVoorMeer`: zij laten het ook voor
meer uitgiften tegelijk toe; `statutenEis`: hun eigen eis aan de stemming, en of daaraan is voldaan. Van het een afwijken is niet van het ander afwijken. -/
@[artikel "2:206a" 1]
def art2_206a_uitsluiten (voorEenUitgifte statutenVoorMeer : Bool) (s : Stemming) (statutenEis : Option Bool) : Bool := (voorEenUitgifte || statutenVoorMeer) && statutenEis.getD s.volstrekt

/-- Art. 2:206a lid 4 en 5: de aankondiging is goed: schriftelijk (of elektronisch, als de statuten dat niet uitsluiten) aan alle aandeelhouders, met "het tijdvak", en het recht loopt ten minste vier weken na de dag van verzending. Eindigen die in een
weekend of op een feestdag, dan verlengt de Algemene termijnenwet ze. -/
@[artikel "2:206a" 4, artikel "2:206a" 5]
def art2_206a_aankondiging (aanAllen tijdvakVermeld elektronisch statutenWeigerenElektronisch : Bool) (verzonden laatsteDag : Dag) : Bool :=
  aanAllen && tijdvakVermeld && !(elektronisch && statutenWeigerenElektronisch) && (AlgemeneTermijnenwet.einddag verzonden (.weken 4)).any (· ≤ laatsteDag)

/-- **Een bv geeft vier weken bedenktijd, een nv twee.** Een meerderheid kan het voorkeursrecht passeren, ook als bijna niemand kwam, maar elke keer opnieuw. -/
theorem art2_206a_vierWeken : let d := Datum.nr ⟨2026, 9, 1⟩; let s : Stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 10, geplaatst := 100 }
    art2_206a_aankondiging true true true false d (d + 28) = true ∧ art2_206a_aankondiging true true true false d (d + 27) = false ∧ (Emissieaankondiging.brieven true true d).genoegTijd true (d + 14) = true ∧ art2_206a_aankondiging false true false false d (d + 28) = false ∧ art2_206a_aankondiging true false false false d (d + 28) = false ∧
    art2_206a_aankondiging true true true true d (d + 28) = false ∧ art2_206a_aankondiging true true false true d (d + 28) = true ∧ art2_96a_lid6_uitgesloten .algemeneVergadering true s none none d = false ∧
    art2_206a_uitsluiten true false s none = true ∧ art2_206a_uitsluiten false false s none = false ∧ art2_206a_uitsluiten true false { s with voor := 5 } none = false ∧ art2_206a_uitsluiten true false s (some false) = false ∧
    art2_206a_uitsluiten false false s (some true) = false ∧ art2_206a_uitsluiten false true s (some true) = true ∧ art2_206a_uitsluiten true false { s with voor := 5 } (some true) = true := by decide +kernel

/-- **Gaat de brief op zaterdag de deur uit, dan loopt het voorkeursrecht door tot maandag**: vier weken na zaterdag 3 oktober is zaterdag 31 oktober, dus tot en met 2 november. Bij de twee weken van de nv gaat het net zo. -/
theorem art2_206a_zaterdag : let d := Datum.nr ⟨2026, 10, 3⟩
    art2_206a_aankondiging true true false false d (Datum.nr ⟨2026, 10, 31⟩) = false ∧ art2_206a_aankondiging true true false false d (Datum.nr ⟨2026, 11, 2⟩) = true ∧
    (Emissieaankondiging.brieven true true d).genoegTijd true (d + 14) = false ∧ (Emissieaankondiging.brieven true true d).genoegTijd true (d + 16) = true := by decide +kernel

/-! ## De uitkeringstoets (art. 2:207 lid 2 en 3, 2:208 lid 6 en 2:216 lid 1–4) -/

/-- Wat een bv kwijt mag: het eigen vermogen boven de reserves die wet of statuten voorschrijven. Het gestorte kapitaal telt niet mee. -/
@[artikel "2:207" 2, artikel "2:208" 6, artikel "2:216" 1]
def Vermogensstand.vrijBv (v : Vermogensstand) : Nat := (v.eigenVermogen - v.verplichteReserves).toNat

/-- **Een bv kan ook haar gestorte kapitaal uitkeren, een nv nooit.** Het verschil is precies dat kapitaal, zolang het er nog is. -/
theorem vrijBv_kapitaal (v : Vermogensstand) : v.vrij ≤ v.vrijBv ∧ ((v.gestortEnOpgevraagd + v.verplichteReserves : Int) ≤ v.eigenVermogen → v.vrijBv = v.vrij + v.gestortEnOpgevraagd) := by
  simp only [Vermogensstand.vrij, Vermogensstand.vrijBv]; omega

/-- De twee toetsen voordat geld de bv verlaat. -/
@[artikel "2:207" 2, artikel "2:216" 1, artikel "2:216" 2]
structure Uitkeringstoets where
  stand : Vermogensstand
  /-- Het bestuur weet of behoort te voorzien dat de bv daarna haar opeisbare schulden niet kan blijven betalen. -/
  voorzienbaarNietBetalen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:216 lid 2: het bestuur keurt goed. Het mag alleen weigeren als de bv daarna niet meer kan betalen, en moet dat dan ook. -/
@[artikel "2:207" 2, artikel "2:216" 2]
def Uitkeringstoets.bestuurKeurtGoed (t : Uitkeringstoets) : Bool := !t.voorzienbaarNietBetalen

/-- Wie over uitkeringen besluit (art. 2:216 lid 1). `statuten`: een ander orgaan dat zij aanwijzen. -/
@[artikel "2:216" 1]
def art2_216_bevoegd (statuten : Option Vennootschapsorgaan) : Vennootschapsorgaan := (statuten.filter (·.orgaan)).getD .algemeneVergadering

/-- Art. 2:216 lid 1 en 2: het besluit tot uitkering heeft gevolg: van het bevoegde orgaan, binnen de vrije ruimte, en met goedkeuring van het bestuur. De statuten kunnen de bevoegdheid ook beperken; `maximum`: hooguit dit bedrag. Gekozen lezing van "voor
zover": gaat het bedrag over de grens, dan werkt het hele besluit niet. -/
@[artikel "2:216" 1, artikel "2:216" 2]
def art2_216_werkt (door : Vennootschapsorgaan) (statuten : Option Vennootschapsorgaan) (bedrag : Nat) (t : Uitkeringstoets) (bestuurGafGoedkeuring : Bool) (maximum : Option Nat := none) : Bool :=
  door == art2_216_bevoegd statuten && decide (bedrag ≤ t.stand.vrijBv) && maximum.all (bedrag ≤ ·) && bestuurGafGoedkeuring

/-- **Het bestuur is de poortwachter: zonder zijn ja is het dividendbesluit lucht.** Weigeren om een andere reden, zoals een plan om te investeren, mag het niet. Verder dan de vrije ruimte kan niemand gaan. -/
theorem art2_216_poortwachter : let t : Uitkeringstoets := { stand := ⟨1000, 600, 300⟩ }
    art2_216_werkt .algemeneVergadering none 700 t t.bestuurKeurtGoed = true ∧ art2_216_werkt .algemeneVergadering none 701 t t.bestuurKeurtGoed = false ∧ (t.stand.vrij = 100) ∧ art2_216_werkt .algemeneVergadering none 700 t false = false ∧
    ({ t with voorzienbaarNietBetalen := true } : Uitkeringstoets).bestuurKeurtGoed = false ∧ art2_216_werkt .bestuur none 1 t true = false ∧ art2_216_werkt .bestuur (some .bestuur) 1 t true = true ∧ art2_216_werkt .algemeneVergadering (some .bestuur) 1 t true = false ∧
    art2_216_bevoegd (some .buitenstaander) = .algemeneVergadering ∧ art2_216_werkt .algemeneVergadering none 350 t true (some 350) = true ∧ art2_216_werkt .algemeneVergadering none 351 t true (some 350) = false := by decide

/-- Hoe een uitkering wordt gedaan (art. 2:216 lid 11). -/
@[artikel "2:216" 11]
inductive Uitkeringsvorm where
  | geldOfGoed
  /-- Nieuwe aandelen in de bv, of bijschrijven op niet volgestorte aandelen. -/
  | aandelenOfBijschrijving
  deriving DecidableEq, Repr

/-- Waardoor de bv in betalingsproblemen kwam. -/
@[artikel "2:207" 3, artikel "2:207" 5, artikel "2:207d" 1, artikel "2:208" 6, artikel "2:216" 3, artikel "2:216" 11]
inductive Vermogensafgang where
  | uitkering (vorm : Uitkeringsvorm)
  /-- Terugbetaling op aandelen bij kapitaalvermindering (art. 2:208 lid 6). -/
  | terugbetaling
  /-- De bv verkreeg eigen aandelen. -/
  | verkrijging (omNiet algemeneTitel : Bool)
  /-- Een dochter verkreeg aandelen in de bv (art. 2:207d lid 1). -/
  | verkrijgingDoorDochter (omNiet algemeneTitel : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:207 lid 3 en 5, 2:207d lid 1, 2:208 lid 6 en 2:216 lid 3 en 11: het tekort dat hierdoor ontstaat, moet worden vergoed. Niet bij een uitkering in aandelen, een verkrijging om niet of een onder algemene titel. -/
@[artikel "2:207" 3, artikel "2:207" 5, artikel "2:207d" 1, artikel "2:208" 6, artikel "2:216" 3, artikel "2:216" 11]
def Vermogensafgang.vergoedingsplicht : Vermogensafgang → Bool
  | .uitkering v => v == .geldOfGoed
  | .terugbetaling => true
  | .verkrijging omNiet algemeen | .verkrijgingDoorDochter omNiet algemeen => !omNiet && !algemeen

/-- Art. 2:207 lid 3, 2:207d lid 1, laatste zin, en 2:216 lid 3: de bestuurders vergoeden aan de vennootschap; bij een verkrijging door een dochter is dat de dochter (`true`). -/
@[artikel "2:207" 3, artikel "2:207d" 1, artikel "2:216" 3]
def Vermogensafgang.aanDochter : Vermogensafgang → Bool
  | .verkrijgingDoorDochter .. => true
  | _ => false

/-- Art. 2:207 lid 3, 2:208 lid 6 en 2:216 lid 3 en 4: wat deze bestuurder van het tekort hoofdelijk vergoedt. Hij wist of behoorde te voorzien dat de bv niet kon blijven betalen. Net als bij art. 2:248 zijn er twee dingen te bewijzen om vrij te komen, en
telt mee wie feitelijk het beleid bepaalde. De rechterlijk aangestelde is hier alleen de bewindvoerder, niet de bestuurder van de ondernemingskamer. -/
@[artikel "2:207" 3, artikel "2:207d" 1, artikel "2:208" 6, artikel "2:216" 3, artikel "2:216" 4]
def tekortVanBestuurder (door : Vermogensafgang) (tekort : Nat) (kanNietBetalen wistOfBehoorde : Bool) (a : Aangesprokene) : Nat :=
  if door.vergoedingsplicht && kanNietBetalen && wistOfBehoorde && ({ a with doorRechterAangesteld := a.doorRechterAangesteld && !a.alsBestuurderOK } : Aangesprokene).meeAansprakelijk then tekort else 0

/-- Art. 2:207 lid 3, 2:208 lid 6 en 2:216 lid 3: wat een aandeelhouder of verkoper teruggeeft die wist of behoorde te voorzien dat het misging: het tekort, hooguit wat hij kreeg. -/
@[artikel "2:207" 3, artikel "2:207d" 1, artikel "2:208" 6, artikel "2:216" 3]
def tekortVanOntvanger (door : Vermogensafgang) (tekort ontvangen : Nat) (wistOfBehoorde : Bool) : Nat := if door.vergoedingsplicht && wistOfBehoorde then min tekort ontvangen else 0

/-- Art. 2:207 lid 3 en 2:216 lid 3: "Indien de bestuurders de vordering … hebben voldaan", gaat de teruggave van de ontvanger naar hen, naar wat ieder betaalde. Lezing: betaalden zij maar een deel, dan gaat eerst naar de vennootschap wat haar nog aan
het tekort ontbreekt. -/
@[artikel "2:207" 3, artikel "2:208" 6, artikel "2:216" 3]
def teruggaveAanBestuurders (tekort teruggave : Nat) (betaald : List Nat) : List Nat := evenredig (min (min teruggave betaald.sum) (betaald.sum + teruggave - tekort)) betaald

/-- Het tekort met wettelijke rente vanaf de dag van de uitkering of verkrijging. Verrekenen met een vordering op de bv (`_vorderingOpBv`) kan niet. -/
@[artikel "2:207" 3, artikel "2:207d" 1, artikel "2:208" 6, artikel "2:216" 3]
def tekortMetRente (voet : Dag → Nat) (bedrag : Nat) (sinds betaaldOp : Dag) (_vorderingOpBv : Nat) : Nat := bedrag + art6_119_rente voet bedrag sinds betaaldOp

-- Art. 2:207 lid 3 en 2:216 lid 3 verklaren art. 2:248 lid 5 van overeenkomstige toepassing: is het tekort nog niet bekend, dan kan een staat worden opgemaakt.
attribute [artikel "2:207" 3, artikel "2:208" 6, artikel "2:216" 3] art2_138_lid5_staat

/-- **Een aandeelhouder die wist dat de bv op omvallen stond, geeft zijn dividend terug; wie van niets wist, houdt het.** De bestuurder die tekende, staat voor het hele tekort in, met rente. Hij ontkomt als hij bewijst dat het niet aan hem lag en dat hij ingreep. -/
theorem art2_216_terug (v : Nat) : let b := tekortVanBestuurder (.uitkering .geldOfGoed) 500; let o := tekortVanOntvanger (.uitkering .geldOfGoed) 500
    b true true {} = 500 ∧ b true false {} = 0 ∧ b false true {} = 0 ∧ b true true { nietTeWijten := true } = 500 ∧ b true true { nietTeWijten := true, nietNalatig := true } = 0 ∧ b true true { bestuurder := false, feitelijkBeleidsbepaler := true } = 500 ∧
    o 200 true = 200 ∧ o 900 true = 500 ∧ o 200 false = 0 ∧ tekortMetRente (fun _ => 600) 10000 (Datum.nr ⟨2025, 1, 1⟩) (Datum.nr ⟨2026, 1, 1⟩) v = 10600 ∧ art2_138_lid5_staat false = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, rfl⟩
  simp only [tekortMetRente]; decide +kernel

/-- **De bewindvoerder uit een surseance betaalt niet mee, de bestuurder die de ondernemingskamer aanstelde wel.** Voor het tekort in een faillissement zijn zij allebei uitgezonderd (art. 2:248 lid 7). -/
theorem art2_216_aangesteld : let ok : Aangesprokene := { doorRechterAangesteld := true, alsBestuurderOK := true }
    tekortVanBestuurder (.uitkering .geldOfGoed) 500 true true { doorRechterAangesteld := true } = 0 ∧ tekortVanBestuurder (.uitkering .geldOfGoed) 500 true true ok = 500 ∧ ok.meeAansprakelijk = false := by decide

/-- **Bestuurders krijgen nooit meer terug dan zij betaalden, en de bv gaat voor.** Betaalden zij het hele tekort van 500, dan is de teruggave van 200 voor hen; betaalden zij 100, dan houdt de bv alles, want zij komt nog tekort. -/
theorem art2_216_regres : teruggaveAanBestuurders 500 200 [375, 125] = [150, 50] ∧ teruggaveAanBestuurders 500 200 [100] = [0] ∧ teruggaveAanBestuurders 500 200 [400] = [100] ∧ teruggaveAanBestuurders 500 500 [500] = [500] ∧ teruggaveAanBestuurders 500 200 [] = [] ∧ teruggaveAanBestuurders 500 530 [500] = [500] := by decide

/-- **Een geschenk of een fusie levert geen tekort op dat iemand moet vergoeden**, een inkoop of een terugbetaling op aandelen wel. Kocht een dochter de aandelen, dan is zij de schuldeiser. -/
theorem art2_207_lid3_wanneer (a : Aangesprokene) (b : Bool) : tekortVanBestuurder (.verkrijging true b) 500 true true a = 0 ∧ tekortVanBestuurder (.verkrijging b true) 500 true true a = 0 ∧ tekortVanOntvanger (.verkrijging b true) 500 200 true = 0 ∧
    tekortVanBestuurder (.verkrijging false false) 500 true true {} = 500 ∧ tekortVanOntvanger (.verkrijging false false) 500 200 true = 200 ∧ tekortVanBestuurder .terugbetaling 500 true true {} = 500 ∧ tekortVanOntvanger .terugbetaling 500 200 true = 200 ∧
    tekortVanBestuurder (.verkrijgingDoorDochter false false) 500 true true {} = 500 ∧ tekortVanBestuurder (.verkrijgingDoorDochter b true) 500 true true a = 0 ∧ (Vermogensafgang.verkrijgingDoorDochter b b).aanDochter = true ∧ (Vermogensafgang.verkrijging b b).aanDochter = false := by
  cases b <;> simp [tekortVanBestuurder, tekortVanOntvanger, Vermogensafgang.vergoedingsplicht, Vermogensafgang.aanDochter, Aangesprokene.meeAansprakelijk, art2_9_aansprakelijk]

/-! ## Eigen aandelen verkrijgen (art. 2:207–2:207d) -/

/-- De bv verkrijgt aandelen in haar eigen kapitaal, of certificaten daarvan (art. 2:207 lid 6). -/
@[artikel "2:207" 1, artikel "2:207" 4, artikel "2:207" 5, artikel "2:207" 6, artikel "2:207a" 2]
structure InkoopBv where
  volgestort : Bool := true
  omNiet : Bool := false
  prijs : Nat := 0
  /-- Lid 4: de statuten sluiten deze verkrijging uit. -/
  statutenVerbieden : Bool := false
  /-- Lid 5: onder algemene titel, zoals bij een fusie of erfenis. -/
  algemeneTitel : Bool := false
  /-- Daarna zou de bv met haar dochters alle aandelen met stemrecht hebben (art. 2:207a lid 2). -/
  allesMetStem : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:207 lid 2: de vermogensstand laat de prijs toe: na betaling blijven de verplichte reserves gedekt, en de bv kan haar schulden blijven betalen. -/
@[artikel "2:207" 2]
def Uitkeringstoets.laatPrijsToe (t : Uitkeringstoets) (prijs : Nat) : Bool := decide ((t.stand.verplichteReserves : Int) ≤ t.stand.eigenVermogen - prijs) && !t.voorzienbaarNietBetalen

/-- Hoe een verkrijging van eigen aandelen uitpakt (art. 2:207 en 2:207a). -/
@[artikel "2:207" 1, artikel "2:207a" 1, artikel "2:207a" 2]
inductive GevolgInkoopBv where
  | geldig
  /-- Nietig volgens art. 2:207a: de bestuurders staan in voor de schade van een vervreemder te goeder trouw. -/
  | nietig
  /-- Nietig volgens art. 2:207 lid 1: het aandeel is niet volgestort. Voor deze nietigheid noemt de wet geen aansprakelijkheid van de bestuurders. -/
  | nietigNietVolgestort
  /-- Geldig, maar één aandeel met stemrecht gaat over op de gezamenlijke bestuurders. -/
  | eenAandeelNaarBestuurders
  /-- Geldig, maar niet toegestaan: de bestuurders en de verkoper kunnen het tekort moeten vergoeden. -/
  | geldigNietToegestaan
  deriving DecidableEq, Repr

/-- Art. 2:207 en 2:207a lid 1 en 2: het gevolg. Nietig is een verkrijging van niet volgestorte aandelen, ten laste van de verplichte reserves, in strijd met de statuten, of van het laatste aandeel met stemrecht. Kon de bv daarna haar schulden niet betalen, dan is zij wel
geldig, want art. 2:207a noemt dat geval niet. -/
@[artikel "2:207" 1, artikel "2:207" 2, artikel "2:207" 4, artikel "2:207" 5, artikel "2:207a" 1, artikel "2:207a" 2]
def InkoopBv.gevolg (i : InkoopBv) (t : Uitkeringstoets) : GevolgInkoopBv :=
  if i.algemeneTitel then (if i.allesMetStem then .eenAandeelNaarBestuurders else .geldig)
  else if i.statutenVerbieden || i.allesMetStem then .nietig
  else if !i.omNiet && !({ t with voorzienbaarNietBetalen := false } : Uitkeringstoets).laatPrijsToe i.prijs then .nietig
  else if !i.volgestort then .nietigNietVolgestort
  else if i.omNiet then .geldig
  else if t.voorzienbaarNietBetalen then .geldigNietToegestaan else .geldig

/-- Art. 2:207 lid 1: wie over de verkrijging beslist. Een machtiging van de algemene vergadering is niet nodig. -/
@[artikel "2:207" 1]
def art2_207_beslist : Vennootschapsorgaan := .bestuur

/-- **Een bv kan op één aandeel na zichzelf opkopen, en haar bestuur beslist daar alleen over.** Een nv heeft daarvoor een machtiging van de aandeelhouders nodig, en mag haar gestorte kapitaal niet aanspreken. Het laatste aandeel met stem kan de bv niet kopen. -/
theorem art2_207_opkopen : let t : Uitkeringstoets := { stand := ⟨1000, 600, 300⟩ }; let i : InkoopBv := { prijs := 700 }
    i.gevolg t = .geldig ∧ art2_207_beslist = .bestuur ∧ ({ i with prijs := 701 } : InkoopBv).gevolg t = .nietig ∧ i.gevolg { t with voorzienbaarNietBetalen := true } = .geldigNietToegestaan ∧ ({ i with allesMetStem := true } : InkoopBv).gevolg t = .nietig ∧ ({ i with volgestort := false } : InkoopBv).gevolg t = .nietigNietVolgestort ∧ ({ i with volgestort := false, statutenVerbieden := true } : InkoopBv).gevolg t = .nietig ∧ ({ i with volgestort := false, prijs := 701 } : InkoopBv).gevolg t = .nietig ∧ ({ i with volgestort := false, omNiet := true, prijs := 0 } : InkoopBv).gevolg t = .nietigNietVolgestort ∧
    ({ i with statutenVerbieden := true } : InkoopBv).gevolg t = .nietig ∧ ({ omNiet := true } : InkoopBv).gevolg { stand := ⟨0, 0, 300⟩ } = .geldig ∧ ({} : InkoopBv).gevolg { stand := ⟨0, 0, 300⟩ } = .nietig ∧ ({ i with algemeneTitel := true, volgestort := false } : InkoopBv).gevolg t = .geldig ∧
    ({ i with algemeneTitel := true, allesMetStem := true } : InkoopBv).gevolg t = .eenAandeelNaarBestuurders ∧ t.laatPrijsToe 700 = true ∧ ({ t with voorzienbaarNietBetalen := true } : Uitkeringstoets).laatPrijsToe 700 = false ∧
    Inkoop.toegestaan { op := 0, prijs := 100, nominaal := 10, geplaatst := 600 } { stand := t.stand } = false := by decide +kernel

/-- Art. 2:207a lid 1 en 2: wat de bestuurders ieder voor het geheel betalen: aan een verkoper te goeder trouw diens schade door de nietigheid van dit artikel, of aan de vennootschap de waarde van het aandeel dat op hen overging (met rente:
`art2_207a_vergoeding`). -/
@[artikel "2:207a" 1, artikel "2:207a" 2]
def GevolgInkoopBv.bestuurdersBetalen (g : GevolgInkoopBv) (verkoperTeGoederTrouw : Bool) (schadeVerkoper waardeAandeel : Nat) : Nat := match g with
  | .nietig => if verkoperTeGoederTrouw then schadeVerkoper else 0
  | .eenAandeelNaarBestuurders => waardeAandeel
  | _ => 0

/-- Art. 2:207a lid 2 en 2:207d lid 2: welk aandeel met stemrecht overgaat: het laagst genummerde, of zonder nummering een door loting aangewezen aandeel. -/
@[artikel "2:207a" 2, artikel "2:207d" 2]
def aandeelNaarBestuurders (nummers : List Nat) (genummerd : Bool) (geloot : Nat) : Option Nat := if genummerd then nummers.min? else if nummers.contains geloot then some geloot else none

/-- Art. 2:207a lid 3 en 4: hoeveel niet volgestorte aandelen, verkregen onder algemene titel, op deze dag op de bestuurders zijn overgegaan: na drie jaar allemaal, net als bij de nv (art. 2:98a lid 4). -/
@[artikel "2:207a" 3, artikel "2:207a" 4]
def art2_207a_lid3 (sinds : Dag) (aantal : Nat) (op : Dag) : Nat := TijdelijkEigenAandeel.nietVolgestort.naarBestuurders sinds aantal op

/-- Art. 2:207a lid 2, laatste zin, en lid 3, en 2:207d lid 2: wat iedere bestuurder hoofdelijk vergoedt voor aandelen die op de gezamenlijke bestuurders overgingen: hun waarde "ten tijde van de verkrijging", "met de wettelijke rente van dat tijdstip af".
Bij art. 2:207d gaat dat naar de dochter, en telt ook het tijdstip waarop zij dochter werd. `aantal`: hoeveel aandelen overgingen (`art2_207a_lid3`; anders een). -/
@[artikel "2:207a" 2, artikel "2:207a" 3, artikel "2:207d" 2]
def art2_207a_vergoeding (voet : Dag → Nat) (aantal waardePerAandeel : Nat) (tijdstip betaaldOp : Dag) : Nat := aantal * waardePerAandeel + art6_119_rente voet (aantal * waardePerAandeel) tijdstip betaaldOp

/-- **Half betaalde aandelen die na drie jaar bij de bestuurders belanden, kosten hun de waarde, met rente vanaf de dag dat de bv ze kreeg.** Vóór die tijd zijn zij niets verschuldigd. -/
theorem art2_207a_vergoeding_rente : let d := Datum.nr ⟨2025, 1, 1⟩; let na := Datum.nr ⟨2026, 1, 1⟩
    art2_207a_vergoeding (fun _ => 600) 1 10000 d na = 10600 ∧ art2_207a_vergoeding (fun _ => 600) (art2_207a_lid3 d 40 na) 10000 d na = 0 ∧
    art2_207a_vergoeding (fun _ => 0) (art2_207a_lid3 d 40 (Datum.nr ⟨2028, 1, 2⟩)) 100 d (Datum.nr ⟨2028, 1, 2⟩) = 4000 := by decide +kernel

/-- **Erft een bv haar eigen laatste aandeel, dan zijn de bestuurders ineens aandeelhouder.** Zo is er altijd iemand die kan stemmen (art. 2:175). Half betaalde aandelen uit een erfenis mogen drie jaar blijven liggen. -/
theorem art2_207a_laatsteAandeel (g : Bool) : let d := Datum.nr ⟨2023, 9, 1⟩
    GevolgInkoopBv.eenAandeelNaarBestuurders.bestuurdersBetalen g 70 90 = 90 ∧ GevolgInkoopBv.nietig.bestuurdersBetalen true 70 90 = 70 ∧ GevolgInkoopBv.nietig.bestuurdersBetalen false 70 90 = 0 ∧ GevolgInkoopBv.geldig.bestuurdersBetalen g 70 90 = 0 ∧ GevolgInkoopBv.geldigNietToegestaan.bestuurdersBetalen g 70 90 = 0 ∧ GevolgInkoopBv.nietigNietVolgestort.bestuurdersBetalen g 70 90 = 0 ∧
    aandeelNaarBestuurders [5, 3, 8] true 8 = some 3 ∧ aandeelNaarBestuurders [5, 3, 8] false 8 = some 8 ∧ aandeelNaarBestuurders [5, 3, 8] false 9 = none ∧ art2_207a_lid3 d 40 (Datum.nr ⟨2026, 9, 1⟩) = 0 ∧ art2_207a_lid3 d 40 (Datum.nr ⟨2026, 9, 2⟩) = 40 ∧
    art2_175_bv ⟨true, true, true, true, true, false⟩ = false := by cases g <;> decide +kernel

/-- Hoe een dochter aandelen in haar moeder-bv krijgt, voor eigen rekening. -/
@[artikel "2:207d" 1]
inductive DochterverkrijgingBv where
  | nemen
  | omNiet
  /-- Tegen betaling; `instemming`: het bestuur van de moeder stemde in. -/
  | gekocht (instemming : Bool)
  | algemeneTitel
  deriving DecidableEq, Repr

/-- Art. 2:207d lid 1: de verkrijging mag. De tekst "slechts anders dan om niet … indien het bestuur … heeft ingestemd" is gelezen als: tegen betaling alleen met instemming, om niet altijd. -/
@[artikel "2:207d" 1, artikel "2:207d" 3]
def DochterverkrijgingBv.toegestaan : DochterverkrijgingBv → Bool
  | .nemen => false
  | .gekocht i => i
  | .omNiet | .algemeneTitel => true

/-- Art. 2:207d lid 1, derde zin: "Een verkrijging onder bijzondere titel in strijd met de vorige zin is nietig": kopen zonder instemming. Voor nemen, dat de eerste zin verbiedt, noemt het lid geen gevolg. -/
@[artikel "2:207d" 1]
def DochterverkrijgingBv.nietig (d : DochterverkrijgingBv) : Bool := d == .gekocht false

/-- Art. 2:207d lid 1: het bestuur van de moeder mag instemmen: dezelfde toets als bij eigen inkoop (art. 2:207 lid 2). -/
@[artikel "2:207d" 1]
def art2_207d_magInstemmen (moeder : Uitkeringstoets) (prijs : Nat) : Bool := moeder.laatPrijsToe prijs

/-- Art. 2:207d lid 2: hebben moeder en dochters samen alle aandelen met stem "nadat hij dochtermaatschappij is geworden of nadat hij als dochtermaatschappij aandelen … onder algemene titel heeft verkregen", dan gaat er een over op de bestuurders. Koopt een
bestaande dochter het laatste aandeel, dan noemt het lid dat geval niet. -/
@[artikel "2:207d" 2]
def art2_207d_lid2 (dochterGewordenOfAlgemeneTitel : Bool) (metStem bijMoederEnDochters : Nat) (nummers : List Nat) (genummerd : Bool) (geloot : Nat) : Option Nat := if dochterGewordenOfAlgemeneTitel && metStem ≤ bijMoederEnDochters then aandeelNaarBestuurders nummers genummerd geloot else none

/-- **Een dochter van een bv mag onbeperkt aandelen in haar moeder kopen als het bestuur van de moeder ja zegt**; bij een nv moeten zij na drie jaar terug naar een tiende (art. 2:98d lid 3). Nieuwe aandelen nemen kan nooit. -/
theorem art2_207d_dochter : let t : Uitkeringstoets := { stand := ⟨1000, 600, 300⟩ }
    DochterverkrijgingBv.nemen.toegestaan = false ∧ (DochterverkrijgingBv.gekocht (art2_207d_magInstemmen t 700)).toegestaan = true ∧ (DochterverkrijgingBv.gekocht (art2_207d_magInstemmen t 701)).toegestaan = false ∧ DochterverkrijgingBv.omNiet.toegestaan = true ∧ DochterverkrijgingBv.algemeneTitel.toegestaan = true ∧
    DochterverkrijgingBv.nietig (.gekocht false) = true ∧ DochterverkrijgingBv.nietig (.gekocht true) = false ∧ DochterverkrijgingBv.omNiet.nietig = false ∧ DochterverkrijgingBv.algemeneTitel.nietig = false ∧
    art2_207d_lid2 true 100 100 [4, 2] true 0 = some 2 ∧ art2_207d_lid2 true 100 99 [4, 2] true 0 = none ∧ art2_207d_lid2 false 100 100 [4, 2] true 0 = none ∧ art2_98d_lid3_teVeel { sinds := 0, gehouden := 300, geplaatst := 1000 } 300 9999 = 200 := by decide +kernel

/-! ## Kapitaalvermindering (art. 2:208) -/

/-- Art. 2:233 lid 2 en 2:224 lid 2: er kan over het voorstel wettig worden besloten: het lag goed ter inzage, ook voor andere vergadergerechtigden, of alle vergadergerechtigden stemmen in en de bestuurders en
commissarissen konden adviseren. Een geweigerd gratis afschrift (lid 3) is een fout, maar houdt het besluit niet tegen. -/
@[artikel "2:233" 2, artikel "2:233" 4]
def art2_233_kanBesluiten (v : Wijzigingsvoorstel) (allenStemmenIn adviesMogelijk : Bool) : Bool := v.terInzage || (allenStemmenIn && adviesMogelijk)

/-- Een besluit tot vermindering van het geplaatste kapitaal van een bv. -/
@[artikel "2:208" 1, artikel "2:208" 2, artikel "2:208" 5, artikel "2:208" 6]
structure VerminderingBv where
  wijze : Verminderingswijze
  /-- Lid 2: alle betrokken aandeelhouders stemmen in met intrekking. -/
  betrokkenenStemmenIn : Bool := false
  aandelenEnUitvoering : Bool := true
  stemming : Stemming
  /-- De statuten sluiten wijziging uit (art. 2:231 lid 1 en 3); dat telt alleen bij afstempelen. -/
  wijzigingUitgesloten : Bool := false
  /-- De statuten vragen meer, zoals een grotere meerderheid (art. 2:230 lid 1 en 2:231 lid 2); `some b`: daaraan is al dan niet voldaan. -/
  zwaardereEis : Option Bool := none
  /-- Lid 4: de bepaling dat alleen op deze soort kan worden terugbetaald of ontheven, kwam er na de uitgifte; `some b`: alle houders van die soort stemden daar al dan niet mee in. -/
  soortbepalingNadien : Option Bool := none
  /-- Lid 5: de oproeping vermeldt het doel en de wijze van uitvoering. -/
  doelEnWijzeVermeld : Bool := true
  /-- Lid 5: hoe het voorstel is neergelegd ("Het tweede, derde en vierde lid van artikel 233"). -/
  voorstel : Wijzigingsvoorstel := {}
  /-- Art. 2:224 lid 2: alle vergadergerechtigden vinden goed dat erover wordt besloten, en bestuurders en commissarissen konden vooraf adviseren. -/
  allenStemmenInMetBesluiten : Bool := false
  adviesMogelijk : Bool := false
  /-- Lid 6: wat aan aandeelhouders wordt terugbetaald, en van welke stortingsplicht zij worden ontheven. -/
  terugbetaling : Nat := 0
  ontheffing : Nat := 0
  /-- Bij terugbetaling: de goedkeuring van het bestuur (art. 2:216 lid 2). -/
  bestuurKeurtGoed : Bool := false
  /-- Art. 2:231 lid 4: per soort of aanduiding aan wier rechten het afstempelen "specifiek afbreuk doet": die groep keurde goed, of de wijziging was
  bij de toekenning van het recht voorbehouden. Of een verlaging een groep specifiek schaadt, volgt niet uit de verdeling alleen; leeg: geen enkele groep. -/
  benadeeldeGroepen : List Bool := []
  deriving DecidableEq, Repr

/-- Art. 2:208 lid 3 en 4: de wijze van vermindering. De bedragen van dit besluit beslissen of er bij het afstempelen iets wordt terugbetaald of kwijtgescholden, niet de vlag van `Verminderingswijze`. Een bepaling voor deze soort van na de uitgifte telt als
alle houders ervan instemden. -/
@[artikel "2:208" 3, artikel "2:208" 4]
def VerminderingBv.wijzeMetBedragen (v : VerminderingBv) : Verminderingswijze := match v.wijze with
  | .afstempelen _ verdeling vooraf allen => .afstempelen (decide (0 < v.terugbetaling + v.ontheffing)) verdeling (vooraf || v.soortbepalingNadien == some true) allen
  | w => w

/-- Art. 2:208 lid 2–4: deze vermindering kan. De gevallen van art. 2:99 lid 2–4 gelden ook hier; daarnaast kan elke intrekking als de betrokkenen instemmen. Een soort of uitgelote aandelen intrekken op grond van de statuten kan alleen "met terugbetaling".
Ontheffing van de stortingsplicht kan alleen bij vermindering van het bedrag van de aandelen (lid 4). -/
@[artikel "2:208" 2, artikel "2:208" 3, artikel "2:208" 4]
def VerminderingBv.kan (v : VerminderingBv) : Bool :=
  let metTerugbetaling := match v.wijze with
    | .heleSoortIntrekken _ | .uitgeloteIntrekken _ _ => decide (0 < v.terugbetaling)
    | _ => true
  (v.ontheffing == 0 || v.wijze.bijStatutenwijziging) && ((v.wijzeMetBedragen.kan && metTerugbetaling) || (v.betrokkenenStemmenIn && !v.wijze.bijStatutenwijziging))

/-- Art. 2:208 lid 1 met 2:230 lid 1 en 2:231 lid 1–3: het besluit is aangenomen. Afstempelen gebeurt "bij statutenwijziging"; sluiten de statuten die uit, dan zijn algemene stemmen van het hele kapitaal nodig. -/
@[artikel "2:208" 1, artikel "2:231" 1, artikel "2:231" 2, artikel "2:231" 3]
def VerminderingBv.aangenomen (v : VerminderingBv) : Bool :=
  Statutenwijziging.aangenomen { uitgesloten := v.wijzigingUitgesloten && v.wijze.bijStatutenwijziging, beperking := v.zwaardereEis, stemming := v.stemming }

-- Art. 2:208 lid 3 en 4: per soort of over alle aandelen bekeken, zoals art. 2:99 lid 3 en 4. De bepaling van na de uitgifte zit in `VerminderingBv.wijzeMetBedragen`.
attribute [artikel "2:208" 3, artikel "2:208" 4] Verminderingswijze.perSoort

/-- Art. 2:208 lid 1 en 5: de vergadering kan wettig besluiten: de oproeping vermeldt doel en wijze van uitvoering, en het voorstel lag ter inzage zoals bij een statutenwijziging (art. 2:233 lid 2–4). Bij afstempelen worden de statuten gewijzigd; dan geldt
art. 2:233 lid 1 zelf en is ook die wijziging gemeld. Een gebrek telt niet als alle vergadergerechtigden met de besluitvorming instemmen en bestuurders en commissarissen vooraf konden adviseren (art. 2:224 lid 2). -/
@[artikel "2:208" 1, artikel "2:208" 5]
def VerminderingBv.voorbereid (v : VerminderingBv) : Bool :=
  art2_233_kanBesluiten { v.voorstel with gemeld := v.doelEnWijzeVermeld && (v.voorstel.gemeld || !v.wijze.bijStatutenwijziging) } v.allenStemmenInMetBesluiten v.adviesMogelijk

/-- Art. 2:208: het besluit is geldig, en bij terugbetaling ook goedgekeurd; zonder die goedkeuring heeft het nog geen gevolgen (art. 2:216 lid 2). Afstempelen werkt pas als er ook een notariële akte van de statutenwijziging is (art. 2:234). Schuldeisers hebben geen verzet zoals bij de nv. Terugbetaling en ontheffing kunnen alleen uit het vermogen boven de verplichte reserves (lid 6, tweede zin); de goedkeuring van het bestuur (art. 2:216
lid 2) is alleen nodig bij "terugbetaling op aandelen" (lid 6, eerste zin). Afstempelen is een statutenwijziging: een groep aandeelhouders die er specifiek
door wordt benadeeld, moet het goedkeuren (art. 2:231 lid 4). Gekozen lezing van "voor zover" in lid 6: gaat het bedrag boven de vrije ruimte uit, dan
is het hele besluit ongeldig. Andere lezing: alleen het meerdere is niet toegestaan. -/
@[artikel "2:208" 1, artikel "2:208" 5, artikel "2:208" 6, artikel "2:231" 4]
def VerminderingBv.geldig (v : VerminderingBv) (t : Uitkeringstoets) : Bool :=
  v.kan && v.aandelenEnUitvoering && v.aangenomen && v.voorbereid && (v.terugbetaling == 0 || v.bestuurKeurtGoed) &&
    (!v.wijze.bijStatutenwijziging || v.benadeeldeGroepen.all id) && decide (v.terugbetaling + v.ontheffing ≤ t.stand.vrijBv)

/-- Art. 2:208 lid 4, eerste zin: ontheffing van de stortingsplicht kan "slechts … ter uitvoering van een besluit tot vermindering van het bedrag van de aandelen". Voor terugbetaling staat dat er, anders dan in art. 2:99 lid 4, niet. -/
@[artikel "2:208" 4]
def art2_208_lid4_ontheffingKan (besluit : Option VerminderingBv) (t : Uitkeringstoets) : Bool :=
  besluit.any fun v => v.geldig t && v.wijze.bijStatutenwijziging && decide (0 < v.ontheffing)

/-- **Verbieden de statuten elke wijziging, dan kan een gewone meerderheid ook de aandelen niet afstempelen.** Aandelen intrekken is geen statutenwijziging en kan dan nog wel. -/
theorem art2_208_uitgesloten : let t : Uitkeringstoets := { stand := ⟨1000, 600, 300⟩ }; let v : VerminderingBv := { wijze := .afstempelen false .alleAandelen false false, wijzigingUitgesloten := true, stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 40, geplaatst := 100 } }
    v.geldig t = false ∧ ({ v with wijzigingUitgesloten := false } : VerminderingBv).geldig t = true ∧ ({ v with wijze := .eigenAandelenIntrekken } : VerminderingBv).geldig t = true ∧ ({ v with stemming := { voor := 10, uitgebracht := 10, vertegenwoordigd := 100, geplaatst := 100 } } : VerminderingBv).geldig t = true ∧
    ({ v with wijzigingUitgesloten := false, zwaardereEis := some false } : VerminderingBv).geldig t = false ∧ ({ v with wijze := .eigenAandelenIntrekken, zwaardereEis := some false } : VerminderingBv).geldig t = false := by decide

/-- **Een soort waarvan de statuten zeggen dat zij tegen betaling kan worden ingetrokken, kan niet voor niets worden ingetrokken**, tenzij de houders het goedvinden. Voor uitgelote aandelen geldt hetzelfde. -/
theorem art2_208_lid2_metTerugbetaling : let t : Uitkeringstoets := { stand := ⟨1000, 600, 300⟩ }; let v : VerminderingBv := { wijze := .heleSoortIntrekken true, bestuurKeurtGoed := true, stemming := { voor := 6, uitgebracht := 10 } }
    v.geldig t = false ∧ ({ v with terugbetaling := 1 } : VerminderingBv).geldig t = true ∧ ({ v with betrokkenenStemmenIn := true } : VerminderingBv).geldig t = true ∧
    ({ v with wijze := .uitgeloteIntrekken true true } : VerminderingBv).geldig t = false ∧ ({ v with wijze := .uitgeloteIntrekken true true, terugbetaling := 1 } : VerminderingBv).geldig t = true ∧ ({ v with wijze := .heleSoortIntrekken false, terugbetaling := 1 } : VerminderingBv).geldig t = false := by decide

/-- **Terugbetalen op alleen de preferente aandelen kan bij een bv ook als dat later in de statuten kwam, maar dan moesten alle preferente houders ermee instemmen.** -/
theorem art2_208_lid4_nadien : let t : Uitkeringstoets := { stand := ⟨1000, 600, 300⟩ }; let v : VerminderingBv := { wijze := .afstempelen true .binnenSoort false false, terugbetaling := 100, bestuurKeurtGoed := true, stemming := { voor := 6, uitgebracht := 10 } }
    v.geldig t = false ∧ ({ v with soortbepalingNadien := some false } : VerminderingBv).geldig t = false ∧ ({ v with soortbepalingNadien := some true } : VerminderingBv).geldig t = true := by decide

/-- **Een bv kan haar kapitaal verlagen zonder twee maanden op de schuldeisers te wachten**, maar gaat er geld naar de aandeelhouders, dan moet het bestuur dat wel goedkeuren. En anders dan bij een nv kan elk aandeel worden ingetrokken als de houder dat goedvindt. -/
theorem art2_208_zonderVerzet : let d := Datum.nr ⟨2026, 9, 1⟩; let t : Uitkeringstoets := { stand := ⟨1000, 600, 300⟩ }; let v : VerminderingBv := { wijze := .eigenAandelenIntrekken, stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 10, geplaatst := 100 } }
    v.geldig t = true ∧ ({ aangekondigd := some d } : Verminderingsverzet).vanKracht d = false ∧ ({ v with terugbetaling := 700 } : VerminderingBv).geldig t = false ∧ ({ v with terugbetaling := 700, bestuurKeurtGoed := t.bestuurKeurtGoed } : VerminderingBv).geldig t = true ∧ ({ v with terugbetaling := 701, bestuurKeurtGoed := true } : VerminderingBv).geldig t = false ∧
    ({ v with wijze := .andereIntrekken } : VerminderingBv).geldig t = false ∧ ({ v with wijze := .andereIntrekken, betrokkenenStemmenIn := true } : VerminderingBv).geldig t = true ∧ Verminderingswijze.andereIntrekken.kan = false ∧
    ({ v with wijze := .afstempelen true .ongelijk false false, betrokkenenStemmenIn := true } : VerminderingBv).geldig t = false ∧ ({ v with wijze := .afstempelen true .ongelijk false true } : VerminderingBv).geldig t = true ∧ ({ v with stemming := { v.stemming with voor := 5 } } : VerminderingBv).geldig t = false ∧
    ({ v with doelEnWijzeVermeld := false } : VerminderingBv).geldig t = false ∧ ({ v with aandelenEnUitvoering := false } : VerminderingBv).geldig t = false ∧ (Verminderingswijze.afstempelen true .binnenSoort true false).perSoort = true := by decide +kernel

/-- **Bij een bv herstelt instemming met het stemmen een slordige oproeping, bij een nv alleen een unaniem besluit.** Het bestuur en de commissarissen moeten dan wel vooraf hebben kunnen adviseren. Het bestuur keurt terugbetaling goed; voor ontheffing van
de stortingsplicht is alleen genoeg vermogen nodig. -/
theorem art2_208_lid5_voorbereiding : let t : Uitkeringstoets := { stand := ⟨1000, 600, 300⟩ }; let s : Stemming := { voor := 60, uitgebracht := 100, vertegenwoordigd := 100, geplaatst := 100 }; let v : VerminderingBv := { wijze := .afstempelen true .alleAandelen false false, stemming := s }
    let zonder (v : VerminderingBv) : List VerminderingBv := [{ v with doelEnWijzeVermeld := false }, { v with voorstel := { woordelijk := false } }]
    v.geldig t = true ∧ ({ v with voorstel := { gemeld := false } } : VerminderingBv).geldig t = false ∧ ({ v with voorstel := { gemeld := false }, allenStemmenInMetBesluiten := true, adviesMogelijk := true } : VerminderingBv).geldig t = true ∧
    ({ v with wijze := .eigenAandelenIntrekken, voorstel := { gemeld := false } } : VerminderingBv).geldig t = true ∧ ({ v with ontheffing := 700 } : VerminderingBv).geldig t = true ∧ ({ v with ontheffing := 701, bestuurKeurtGoed := true } : VerminderingBv).geldig t = false ∧
    ({ v with ontheffing := 400, terugbetaling := 300 } : VerminderingBv).geldig t = false ∧ ({ v with ontheffing := 400, terugbetaling := 300, bestuurKeurtGoed := true } : VerminderingBv).geldig t = true ∧
    ({ v with ontheffing := 401, terugbetaling := 300, bestuurKeurtGoed := true } : VerminderingBv).geldig t = false ∧
    (zonder v).map (·.geldig t) = [false, false] ∧ (zonder { v with allenStemmenInMetBesluiten := true, adviesMogelijk := true }).map (·.geldig t) = [true, true] ∧
    (zonder { v with allenStemmenInMetBesluiten := true }).map (·.geldig t) = [false, false] ∧ (zonder { v with adviesMogelijk := true }).map (·.geldig t) = [false, false] ∧
    Verminderingsbesluit.geldig { wijze := v.wijze, stemming := s, doelEnWijzeVermeld := false } = false ∧ Verminderingsbesluit.geldig { wijze := v.wijze, stemming := { s with voor := 100 }, doelEnWijzeVermeld := false } = true ∧
    art2_208_lid4_ontheffingKan none t = false ∧ art2_208_lid4_ontheffingKan (some { v with ontheffing := 1 }) t = true ∧ art2_208_lid4_ontheffingKan (some { v with ontheffing := 1, aandelenEnUitvoering := false }) t = false ∧
    art2_208_lid4_ontheffingKan (some v) t = false ∧ art2_208_lid4_ontheffingKan (some { v with terugbetaling := 700, bestuurKeurtGoed := true }) t = false ∧ art2_208_lid4_ontheffingKan (some { v with wijze := .eigenAandelenIntrekken, ontheffing := 1 }) t = false := by decide

/-- **Tast het verlagen van het bedrag de rechten van de preferente houders specifiek aan, dan moeten zij dat zelf goedkeuren** (art. 2:231 lid 4). Eigen aandelen
intrekken is geen statutenwijziging; daar geldt die eis niet. -/
theorem art2_208_benadeeldeSoort : let t : Uitkeringstoets := { stand := ⟨1000, 600, 300⟩ }
    let v : VerminderingBv := { wijze := .afstempelen false .binnenSoort false false, stemming := { voor := 6, uitgebracht := 10 } }
    ({ v with benadeeldeGroepen := [false] } : VerminderingBv).geldig t = false ∧ ({ v with benadeeldeGroepen := [true, false] } : VerminderingBv).geldig t = false ∧
    ({ v with benadeeldeGroepen := [true] } : VerminderingBv).geldig t = true ∧
    ({ v with wijze := .eigenAandelenIntrekken, benadeeldeGroepen := [false] } : VerminderingBv).geldig t = true := by decide

/-- **Een verlies van tien procent op soort A en twintig op soort B kan; terugbetalen in die verhouding niet**, ook niet als de statuten terugbetaling op één soort toelaten. -/
theorem art2_208_perSoortVerschillend (vooraf : Bool) : let t : Uitkeringstoets := { stand := ⟨1000, 600, 300⟩ }
    let v : VerminderingBv := { wijze := .afstempelen false .perSoortVerschillend vooraf false, stemming := { voor := 6, uitgebracht := 10 }, bestuurKeurtGoed := true }
    v.geldig t = true ∧ ({ v with terugbetaling := 300 } : VerminderingBv).geldig t = false ∧ ({ v with ontheffing := 300 } : VerminderingBv).geldig t = false ∧ ({ v with wijze := .afstempelen false .binnenSoort true false, terugbetaling := 300 } : VerminderingBv).geldig t = true := by cases vooraf <;> decide

/-- **Wie eigen aandelen intrekt, kan niemand van zijn stortingsplicht ontheffen, en geld teruggeven aan één soort is geen gewone afboeking.** De bedragen beslissen, niet hoe het besluit zich noemt. Verdeeld over alle aandelen, of met een statutaire grond of
ieders instemming, kan het wel. -/
theorem art2_208_lid4_bedragen : let t : Uitkeringstoets := { stand := ⟨1000, 600, 300⟩ }; let v : VerminderingBv := { wijze := .eigenAandelenIntrekken, stemming := { voor := 6, uitgebracht := 10 }, bestuurKeurtGoed := true }
    let stempel (verdeling : Verlagingsverdeling) (vooraf allen : Bool) : VerminderingBv := { v with wijze := .afstempelen false verdeling vooraf allen }
    ({ v with ontheffing := 100 } : VerminderingBv).geldig t = false ∧ ({ v with ontheffing := 100, betrokkenenStemmenIn := true } : VerminderingBv).geldig t = false ∧ ({ v with terugbetaling := 100 } : VerminderingBv).geldig t = true ∧
    (stempel .binnenSoort false false).geldig t = true ∧ ({ stempel .binnenSoort false false with terugbetaling := 700 } : VerminderingBv).geldig t = false ∧ ({ stempel .binnenSoort false false with ontheffing := 1 } : VerminderingBv).geldig t = false ∧
    ({ stempel .alleAandelen false false with terugbetaling := 700 } : VerminderingBv).geldig t = true ∧ ({ stempel .binnenSoort true false with ontheffing := 700 } : VerminderingBv).geldig t = true ∧ ({ stempel .ongelijk false true with terugbetaling := 700 } : VerminderingBv).geldig t = true ∧
    art2_208_lid4_ontheffingKan (some { stempel .alleAandelen false false with ontheffing := 1 }) t = true := by decide

/-! ## De jaarrekening (art. 2:210–2:215) -/

-- Art. 2:210 lid 1–4 en 6–8 en 2:215 stellen dezelfde eisen als art. 2:101 en 2:104; de overige gegevens van art. 2:392 zijn voor nv en bv gelijk.
attribute [artikel "2:210" 1] art2_101_opmaakUiterlijk
attribute [artikel "2:210" 1, artikel "2:210" 2] Jaarstukken.voldoen
attribute [artikel "2:210" 3] art2_101_lid3_vaststelling
attribute [artikel "2:210" 4, artikel "2:210" 6, artikel "2:210" 7] Jaarrekeningbepaling.toegestaan
attribute [artikel "2:210" 8] art2_101_lid7_ontheffing
attribute [artikel "2:215"] tekortDelgbaar

/-- De ondertekening van een jaarrekening in een bv met alleen besturende aandeelhouders (art. 2:210 lid 5). -/
@[artikel "2:210" 5]
structure Directievaststelling where
  /-- Aandeelhouders, bestuurders en commissarissen, en wie tekenden, als nummers. -/
  aandeelhouders : List Nat
  bestuurders : List Nat
  commissarissen : List Nat := []
  getekend : List Nat
  /-- De overige vergadergerechtigden konden van de opgemaakte jaarrekening kennisnemen en stemden allemaal in met deze manier van vaststellen. -/
  overigenKondenZienEnStemdenIn : Bool := true
  statutenSluitenUit : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:210 lid 5: (de handtekeningen stellen de jaarrekening vast, zij geven ook kwijting). -/
@[artikel "2:210" 5]
def Directievaststelling.gevolg (v : Directievaststelling) : Bool × Bool :=
  let ok := !v.aandeelhouders.isEmpty && v.aandeelhouders.all v.bestuurders.contains && (v.bestuurders ++ v.commissarissen).all v.getekend.contains && v.overigenKondenZienEnStemdenIn && !v.statutenSluitenUit
  (ok, ok)

/-- **Wie in zijn eigen bv de jaarrekening tekent, heeft haar meteen vastgesteld en zichzelf kwijting gegeven.** De klok voor het publiceren loopt dan ook: acht dagen (art. 2:394). In een vergadering geeft vaststellen nooit vanzelf kwijting. -/
theorem art2_210_eigenBv : let v : Directievaststelling := { aandeelhouders := [1], bestuurders := [1], getekend := [1] }; let e := art2_10a_eindeBoekjaar 2025 none; let d := Datum.nr ⟨2026, 3, 2⟩
    v.gevolg = (true, true) ∧ (art2_101_lid3_vaststelling false).2 = false ∧ ({ v with aandeelhouders := [1, 2] } : Directievaststelling).gevolg = (false, false) ∧ ({ v with bestuurders := [1, 2] } : Directievaststelling).gevolg = (false, false) ∧ ({ v with commissarissen := [3] } : Directievaststelling).gevolg = (false, false) ∧
    ({ v with overigenKondenZienEnStemdenIn := false } : Directievaststelling).gevolg = (false, false) ∧ ({ v with statutenSluitenUit := true } : Directievaststelling).gevolg = (false, false) ∧ ({ v with aandeelhouders := [] } : Directievaststelling).gevolg = (false, false) ∧ art2_394_uiterlijk e (some d) = d + 8 := by decide +kernel

/-- **Een bv heeft dezelfde termijnen als een nv**: vijf maanden, met uitstel tien. Een kleine bv hoeft geen bestuursverslag te maken, en over de cijfers heeft niemand een veto. -/
theorem art2_210_termijnen (t v w : Nat) (g : Grootte) (o : OverigGegeven) : let e := art2_10a_eindeBoekjaar 2025 none
    art2_101_opmaakUiterlijk e .geen false 0 false = Datum.nr ⟨2026, 5, 31⟩ ∧ art2_101_opmaakUiterlijk e .geen false 9 true = Datum.nr ⟨2026, 10, 31⟩ ∧ art2_101_opmaakUiterlijk e .gereglementeerdeMarkt false 9 true = Datum.nr ⟨2026, 4, 30⟩ ∧ Jaarstukken.voldoen { metBestuursverslag := false } .klein false = true ∧
    o.verplicht .beslotenVennootschap g = o.verplicht .naamlozeVennootschap g ∧ Jaarrekeningbepaling.goedkeuringVereist.toegestaan = false ∧ Jaarrekeningbepaling.bindendVoorstel.toegestaan = false ∧ (Jaarrekeningbepaling.reserveringDoor .bestuur).toegestaan = true ∧
    art2_101_lid7_ontheffing true true true .geen = true ∧ tekortDelgbaar t v w 0 = min t v := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, ?_, rfl, rfl, rfl, rfl, (tekortDelgbaar_wettelijk t v w).1⟩
  cases g <;> cases o <;> rfl

/-- Art. 2:212, eerste zin: de vennootschap zorgde dat de stukken "vanaf de oproep" op kantoor lagen. Per stuk de dag waarop het er lag. `anderen`: het bestuursverslag en de toe te voegen gegevens, voor zover deze bv die moet maken; een kleine bv hoeft dat
niet (art. 2:396 lid 7). -/
@[artikel "2:212"]
def art2_212_opKantoor (oproep : Dag) (jaarrekening : Option Dag) (anderen : List (Option Dag)) : Bool := (jaarrekening :: anderen).all (·.any (· ≤ oproep))

/-- **De cijfers een dag na de oproep klaarleggen is te laat.** Elk stuk dat de bv moet maken, moet er dan al liggen; voor een kleine bv is de jaarrekening genoeg. -/
theorem art2_212_teLaat (d : Dag) : art2_212_opKantoor d (some d) [some d, some d] = true ∧ art2_212_opKantoor d (some d) [] = true ∧ art2_212_opKantoor d (some (d + 1)) [] = false ∧ art2_212_opKantoor d (some d) [none, some d] = false ∧ art2_212_opKantoor d (some d) [some d, some (d + 1)] = false := by
  simp [art2_212_opKantoor]

/-- Art. 2:212, tweede zin: aandeelhouders en andere vergadergerechtigden zien ze gratis; `none`: geen recht op inzage. Buitenstaanders hebben het nooit, omdat een bv geen aandelen aan toonder kent. -/
@[artikel "2:212"]
def art2_212_inzage (vergadergerechtigd : Bool) : Option Nat := if vergadergerechtigd then some 0 else none

/-- **De buurman kan niet op het kantoor van een bv de cijfers komen lezen**, bij een nv met toonderpapieren wel. Hij moet naar het handelsregister. -/
theorem art2_212_buurman (k : Nat) : art2_212_inzage false = none ∧ art2_212_inzage true = some 0 ∧ Stukkenlezer.ander.inzage true true false k = some k := ⟨rfl, rfl, rfl⟩

/-! ## Uitkeren aan wie, en hoeveel (art. 2:216 lid 5–11) -/

/-- Waarop een andere verdeelsleutel berust (art. 2:216 lid 6, tweede zin). -/
@[artikel "2:216" 6]
inductive Sleutelgrond where
  | statuten
  /-- Voor deze keer; `allen`: alle aandeelhouders stemden in. -/
  | dezeKeer (allen : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:216 lid 5 en 6: de winst per aandeel: naar de verplichte storting op het nominale bedrag, zonder de aandelen die de bv zelf houdt, tenzij de statuten anders bepalen. Van de sleutel kan ook "telkens met instemming van alle aandeelhouders" worden
afgeweken; mist er een, dan geldt de gewone sleutel. -/
@[artikel "2:216" 5, artikel "2:216" 6]
def art2_216_verdeel (winst : Nat) (aandelen : List Winstaandeel) (statutenEigenTellenMee : Bool) (andereSleutel : Option (List Nat × Sleutelgrond)) : List Nat :=
  ({ zonderEigen := !statutenEigenTellenMee, sleutel := (andereSleutel.filter (·.2 != .dezeKeer false)).map (·.1) } : Winstregeling).verdeel winst aandelen

/-- Wat een soort of aanduiding aandelen volgens de statuten krijgt (art. 2:216 lid 7). -/
@[artikel "2:216" 7]
structure Winstsoort where
  /-- Haar deel van de winst. -/
  winst : Nat
  deeltInReserves : Bool := false
  stemrechtloos : Bool := false
  deriving DecidableEq, Repr

/-- Een statutaire regel over de verdeling van de winst (art. 2:216 lid 6–8). -/
@[artikel "2:216" 7, artikel "2:216" 8]
structure WinstbepalingBv where
  soorten : List Winstsoort
  /-- Alle houders van aandelen die er door de wijziging op achteruitgaan, stemden in. -/
  benadeeldenStemdenIn : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:216 lid 7 en 8 en 2:228 lid 5: de regel kan. Een soort zonder winst is toegestaan, maar niet als zij ook geen stem en geen deel in de reserves heeft: dan zou er geen aandeel over zijn (art. 2:190). -/
@[artikel "2:216" 7, artikel "2:216" 8, artikel "2:228" 5, artikel "2:190"]
def WinstbepalingBv.toegestaan (w : WinstbepalingBv) : Bool := w.benadeeldenStemdenIn && w.soorten.all fun s => art2_190_aandeel (!s.stemrechtloos) (decide (0 < s.winst) || s.deeltInReserves)

-- Art. 2:216 lid 9 en 10 luiden als art. 2:105 lid 7 en 10.
attribute [artikel "2:216" 9] art2_105_lid7_laatsteDag
attribute [artikel "2:216" 10] art2_105_lid10_reserveren

/-- **Een bv kan aandelen zonder winst hebben, een nv niet.** Wel moet iedereen die inlevert, ja zeggen, en een aandeel zonder winst, zonder deel in de reserves én zonder stem bestaat niet. Aandelen die de bv zelf heeft, delen niet mee, bij een nv wel. -/
theorem art2_216_zonderWinst : let eigen : List Winstaandeel := [{ verplichtGestort := 100 }, { verplichtGestort := 100, vanVennootschap := true }]
    WinstbepalingBv.toegestaan { soorten := [{ winst := 1 }, { winst := 0 }] } = true ∧ Winstregeling.toegestaan { sleutel := some [1, 0] } = false ∧ WinstbepalingBv.toegestaan { soorten := [{ winst := 1 }, { winst := 0, stemrechtloos := true }] } = false ∧ WinstbepalingBv.toegestaan { soorten := [{ winst := 1 }, { winst := 1, stemrechtloos := true }] } = true ∧
    WinstbepalingBv.toegestaan { soorten := [{ winst := 1 }, { winst := 0, deeltInReserves := true, stemrechtloos := true }] } = true ∧ WinstbepalingBv.toegestaan { soorten := [{ winst := 1 }, { winst := 0 }], benadeeldenStemdenIn := false } = false ∧ art2_216_verdeel 1000 eigen false none = [1000, 0] ∧ Winstregeling.verdeel {} 1000 eigen = [500, 500] ∧ art2_216_verdeel 1000 eigen true none = [500, 500] ∧
    art2_216_verdeel 1000 [{ verplichtGestort := 100 }, { verplichtGestort := 25 }] false none = [800, 200] ∧ art2_216_verdeel 1000 [{ verplichtGestort := 100 }, { verplichtGestort := 25 }] false (some ([1, 1], .statuten)) = [500, 500] ∧
    art2_216_verdeel 1000 [{ verplichtGestort := 100 }, { verplichtGestort := 25 }] false (some ([1, 1], .dezeKeer true)) = [500, 500] ∧ art2_216_verdeel 1000 [{ verplichtGestort := 100 }, { verplichtGestort := 25 }] false (some ([1, 1], .dezeKeer false)) = [800, 200] ∧
    art2_105_lid7_laatsteDag (Datum.nr ⟨2021, 5, 1⟩) (some 3) = some (Datum.nr ⟨2026, 5, 1⟩) ∧ art2_105_lid10_reserveren false 100 40 = 0 := by decide +kernel

/-- **Dividend in aandelen kost de bv geen geld, dus niemand hoeft het terug te betalen**, wat hij ook wist. De goedkeuring van het bestuur blijft wel nodig: lid 11 zondert alleen lid 3 uit. -/
theorem art2_216_stockdividend (t : Uitkeringstoets) (a : Aangesprokene) (b n : Nat) (k w : Bool) : tekortVanBestuurder (.uitkering .aandelenOfBijschrijving) n k w a = 0 ∧ tekortVanOntvanger (.uitkering .aandelenOfBijschrijving) n b w = 0 ∧
    tekortVanOntvanger (.uitkering .geldOfGoed) 500 200 true = 200 ∧ art2_216_werkt .algemeneVergadering none b t false = false := by
  refine ⟨by simp [tekortVanBestuurder, Vermogensafgang.vergoedingsplicht], by simp [tekortVanOntvanger, Vermogensafgang.vergoedingsplicht], by decide, by simp [art2_216_werkt]⟩

end Wetgeving.BurgerlijkWetboek
