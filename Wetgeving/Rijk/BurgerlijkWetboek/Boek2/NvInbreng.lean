import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Aandelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 3: handelen voor de oprichting en inbreng (art. 2:93–2:94c)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Bedragen zijn hele eurocenten.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Namens een nv in oprichting (art. 2:93) -/

/-- Een rechtshandeling die de oprichters de nv in de akte kunnen laten doen (art. 2:93 lid 4). -/
@[artikel "2:93" 4]
inductive Oprichtershandeling where
  | aandelenUitgeven | stortingAanvaarden | bestuurderAanstellen | commissarisBenoemen | oprichtingskostenBetalen
  /-- De rechtshandelingen van art. 2:94 lid 1. -/
  | bijzondereHandeling
  /-- Bijvoorbeeld een pand huren of personeel aannemen. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:93 lid 4: de akte van oprichting zelf bindt de nv aan deze handeling. -/
@[artikel "2:93" 4]
def Oprichtershandeling.inAkte (h : Oprichtershandeling) : Bool := h != .anders

/-- Een rechtshandeling namens een nv die nog moet worden opgericht. -/
@[artikel "2:93" 1, artikel "2:93" 2, artikel "2:93" 3]
structure Voorhandeling where
  handeling : Oprichtershandeling := .anders
  /-- Zij is in de akte van oprichting opgenomen. -/
  inOprichtingsakte : Bool := false
  /-- De nv bekrachtigde haar na de oprichting, uitdrukkelijk of stilzwijgend. -/
  bekrachtigd : Bool := false
  /-- Er is uitdrukkelijk bedongen dat de handelende personen niet zelf vastzitten. -/
  uitdrukkelijkAnders : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:93 lid 1 en 4: de nv heeft rechten en verplichtingen uit de handeling. -/
@[artikel "2:93" 1, artikel "2:93" 4]
def Voorhandeling.bindtVennootschap (v : Voorhandeling) : Bool := v.bekrachtigd || (v.inOprichtingsakte && v.handeling.inAkte)

/-- Art. 2:93 lid 2: wie handelde, is zelf hoofdelijk verbonden, tot de nv bekrachtigt. -/
@[artikel "2:93" 2]
def Voorhandeling.bindtHandelenden (v : Voorhandeling) : Bool := !v.uitdrukkelijkAnders && !v.bekrachtigd

/-- Art. 2:93 lid 3: wie handelde, moet na de bekrachtiging de schade vergoeden als de nv niet nakomt en hij wist of kon weten dat zij dat niet zou kunnen. Bij een faillissement binnen een jaar na de oprichting wordt die
wetenschap vermoed. `wist`: wat daarover is bewezen of weerlegd; `none`: niets. -/
@[artikel "2:93" 3]
def Voorhandeling.schadeDoorHandelenden (v : Voorhandeling) (nagekomen : Bool) (wist : Option Bool) (opgericht : Dag) (failliet : Option Dag) : Bool :=
  v.bekrachtigd && !nagekomen && wist.getD (failliet.any (· ≤ Kalender.jarenLater opgericht 1))

/-- Art. 2:93 lid 4, tweede zin: een oprichter die bij de handelingen in de akte onzorgvuldig was, is aansprakelijk zoals een bestuurder volgens art. 2:9. -/
@[artikel "2:93" 4]
def art2_93_lid4_oprichterAansprakelijk (h : Oprichtershandeling) (onvoldoendeZorgvuldig ernstigVerwijt nalatig : Bool) : Bool :=
  h.inAkte && art2_9_aansprakelijk onvoldoendeZorgvuldig ernstigVerwijt nalatig

/-- **Wie een winkelpand huurt voor een nv die nog niet bestaat, is zelf huurder tot de nv het overneemt.** De oprichters kunnen dat niet in de akte regelen: huren staat niet in de lijst. Een bestuurder aanstellen wel. -/
theorem art2_93_winkelpand : let h : Voorhandeling := {}
    h.bindtHandelenden = true ∧ h.bindtVennootschap = false ∧ ({ h with inOprichtingsakte := true } : Voorhandeling).bindtVennootschap = false ∧ ({ h with bekrachtigd := true } : Voorhandeling).bindtVennootschap = true ∧
    ({ h with bekrachtigd := true } : Voorhandeling).bindtHandelenden = false ∧ ({ h with uitdrukkelijkAnders := true } : Voorhandeling).bindtHandelenden = false ∧
    ({ handeling := .bestuurderAanstellen, inOprichtingsakte := true } : Voorhandeling).bindtVennootschap = true ∧ ({ handeling := .bestuurderAanstellen } : Voorhandeling).bindtVennootschap = false := by decide

/-- **Een lege nv laten bekrachtigen helpt niet.** Gaat zij binnen een jaar failliet, dan moet de oprichter bewijzen dat hij het niet kon weten. -/
theorem art2_93_binnenJaar : let o := Datum.nr ⟨2026, 3, 1⟩; let v : Voorhandeling := { bekrachtigd := true }
    v.schadeDoorHandelenden false none o (some (Datum.nr ⟨2027, 3, 1⟩)) = true ∧ v.schadeDoorHandelenden false none o (some (Datum.nr ⟨2027, 3, 2⟩)) = false ∧
    v.schadeDoorHandelenden false (some false) o (some o) = false ∧ v.schadeDoorHandelenden false (some true) o none = true ∧ v.schadeDoorHandelenden true (some true) o none = false ∧
    ({} : Voorhandeling).schadeDoorHandelenden false (some true) o none = false ∧ v.schadeDoorHandelenden false none o none = false ∧
    art2_93_lid4_oprichterAansprakelijk .oprichtingskostenBetalen true true false = true ∧ art2_93_lid4_oprichterAansprakelijk .anders true true false = false ∧
    art2_93_lid4_oprichterAansprakelijk .stortingAanvaarden true false false = false := by decide +kernel

/-! ## Geld storten: de bankverklaring (art. 2:93a) -/

/-- Een verklaring over de storting in geld, gehecht aan de akte. -/
@[artikel "2:93a" 1, artikel "2:93a" 3]
structure Bankverklaring where
  /-- Van een financiële onderneming die in de EU of EER het bedrijf van bank mag uitoefenen. -/
  doorBankInEER : Bool := true
  /-- Afgegeven aan de notaris. -/
  aanNotaris : Bool := true
  /-- Onder b: de dag waarop alle bedragen tegelijk op een afzonderlijke rekening stonden die na de oprichting alleen voor de nv is. `none`: onder a, het geld staat er direct na de oprichting. -/
  rekeningstandOp : Option Dag := none
  /-- De nv aanvaardt de stortingen in de akte (nodig bij onder b). -/
  aanvaardInAkte : Bool := true
  /-- Lid 2: bij vreemd geld: de verklaring noemt de tegenwaarde op een dag die volgens art. 2:80a lid 3 telt; `none`: geen vreemd geld. -/
  tegenwaardeOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2:93a lid 1–3: de verklaring volstaat. `koersdag`: de dag van art. 2:80a lid 3 bij vreemd geld (`VreemdeStorting.koersdag`). -/
@[artikel "2:93a" 1, artikel "2:93a" 2, artikel "2:93a" 3]
def Bankverklaring.voldoet (b : Bankverklaring) (oprichting : Dag) (vreemd : Option VreemdeStorting) : Bool :=
  b.doorBankInEER && b.aanNotaris && b.rekeningstandOp.all (fun d => decide (d ≤ oprichting ∧ oprichting ≤ Kalender.maandenLater d 5) && b.aanvaardInAkte) && vreemd.all fun v => b.tegenwaardeOp == some v.koersdag

vereist WetOpHetFinancieelToezicht art "1:1" voor Bankverklaring.voldoet omdat "art. 2:93a lid 3: wat een financiële onderneming en een bank is"

/-- Art. 2:93a lid 4: wat de oprichters hoofdelijk moeten terugbetalen als vóór de oprichting geld van de rekening is gehaald, tot de nv dat uitdrukkelijk bekrachtigt. -/
@[artikel "2:93a" 4]
def art2_93a_lid4_vergoeden (onttrokken : Nat) (uitdrukkelijkBekrachtigd : Bool) : Nat := if uitdrukkelijkBekrachtigd then 0 else onttrokken

/-- Wat de notaris de bank stuurt (art. 2:93a lid 5). -/
@[artikel "2:93a" 5]
inductive Notarisbericht where
  | berichtVanOprichting | verklaringTerug
  deriving DecidableEq, Repr

/-- Art. 2:93a lid 5: het bericht van de notaris aan de bank. -/
@[artikel "2:93a" 5]
def art2_93a_lid5_bericht (opgericht : Bool) : Notarisbericht := if opgericht then .berichtVanOprichting else .verklaringTerug

/-- Art. 2:93a lid 6: bij een storting in vreemd geld na de oprichting ligt de bankverklaring binnen twee weken bij het handelsregister. -/
@[artikel "2:93a" 6]
def art2_93a_lid6_opTijd (gestort : Dag) (neergelegd : Option Dag) : Bool := binnenTermijn gestort (.weken 2) neergelegd

/-- **Een bankafschrift van een half jaar geleden is te oud, en de oprichter mag de verklaring niet zelf meenemen.** Vijf maanden is de grens. Haalt hij het geld er intussen af, dan moet het terug, tenzij de nv het
met zoveel woorden goedvindt. -/
theorem art2_93a_vijfMaanden : let o := Datum.nr ⟨2026, 9, 1⟩; let b : Bankverklaring := { rekeningstandOp := some (Datum.nr ⟨2026, 4, 1⟩) }
    b.voldoet o none = true ∧ ({ b with rekeningstandOp := some (Datum.nr ⟨2026, 3, 31⟩) } : Bankverklaring).voldoet o none = false ∧ ({ b with aanvaardInAkte := false } : Bankverklaring).voldoet o none = false ∧
    ({ b with rekeningstandOp := none, aanvaardInAkte := false } : Bankverklaring).voldoet o none = true ∧ ({ b with aanNotaris := false } : Bankverklaring).voldoet o none = false ∧
    ({ b with doorBankInEER := false } : Bankverklaring).voldoet o none = false ∧ ({ b with rekeningstandOp := some (o + 1) } : Bankverklaring).voldoet o none = false ∧ ({ b with rekeningstandOp := some o } : Bankverklaring).voldoet o none = true ∧
    art2_93a_lid4_vergoeden 500 false = 500 ∧ art2_93a_lid4_vergoeden 500 true = 0 ∧ art2_93a_lid5_bericht false = .verklaringTerug ∧ art2_93a_lid5_bericht true = .berichtVanOprichting ∧
    art2_93a_lid6_opTijd o (some (o + 14)) = true ∧ art2_93a_lid6_opTijd o (some (o + 15)) = false := by decide +kernel

/-- **Bij dollars moet de bank de koers van de juiste dag noemen.** Is maanden voor de oprichting gestort, dan is dat de dag van de oprichting en niet die van de storting. -/
theorem art2_93a_dollars : let o := Datum.nr ⟨2026, 6, 1⟩; let v : VreemdeStorting := { gestortOp := Datum.nr ⟨2026, 3, 1⟩, oprichting := some o, uiterlijk := o }
    ({ tegenwaardeOp := some o } : Bankverklaring).voldoet o (some v) = true ∧ ({ tegenwaardeOp := some v.gestortOp } : Bankverklaring).voldoet o (some v) = false ∧ ({} : Bankverklaring).voldoet o (some v) = false := by
  decide +kernel

/-! ## Bijzondere afspraken bij de oprichting (art. 2:94) -/

/-- De rechtshandelingen van art. 2:94 lid 1. -/
@[artikel "2:94" 1]
inductive Oprichtingsafspraak where
  /-- a: een bijzondere verplichting voor de nv bij het nemen van aandelen. -/
  | bijzondereVerplichting
  /-- b: aandelen op andere voorwaarden dan voor het publiek. -/
  | andereVoorwaardenDanPubliek
  /-- c: een voordeel voor een oprichter of een bij de oprichting betrokken derde. -/
  | voordeelOprichter
  /-- d: inbreng anders dan in geld. -/
  | inbrengInNatura
  /-- Lid 3: de emissieafspraak van art. 2:80 lid 2. -/
  | plaatsingDoorBank
  | gewoon
  deriving DecidableEq, Repr

/-- Art. 2:94 lid 1 en 3: de afspraak moet in haar geheel in de akte of in een aangehecht stuk. -/
@[artikel "2:94" 1, artikel "2:94" 3]
def Oprichtingsafspraak.moetInAkte : Oprichtingsafspraak → Bool
  | .plaatsingDoorBank | .gewoon => false
  | _ => true

/-- Art. 2:94 lid 1 en 2: de nv kan rechten en verplichtingen uit de afspraak krijgen. Bij de oprichting als zij helemaal in de akte staat; daarna met voorafgaande goedkeuring van de algemene vergadering, of als de statuten het
bestuur uitdrukkelijk bevoegd maken. -/
@[artikel "2:94" 1, artikel "2:94" 2, artikel "2:94" 3]
def Oprichtingsafspraak.werkt (a : Oprichtingsafspraak) (naOprichting geheelInAkte goedgekeurdVooraf statutenGevenBevoegdheid : Bool) : Bool :=
  !a.moetInAkte || if naOprichting then goedgekeurdVooraf || statutenGevenBevoegdheid else geheelInAkte

/-- **Een geheime afspraak tussen oprichters is niets waard.** Belooft de nv een oprichter een bonus, dan moet dat in de akte staan. De bank die de aandelen plaatst, hoeft dat niet. -/
theorem art2_94_geheim (g s : Bool) : Oprichtingsafspraak.voordeelOprichter.werkt false false true true = false ∧ Oprichtingsafspraak.voordeelOprichter.werkt false true g s = true ∧
    Oprichtingsafspraak.inbrengInNatura.werkt true true false false = false ∧ Oprichtingsafspraak.inbrengInNatura.werkt true false false true = true ∧ Oprichtingsafspraak.inbrengInNatura.werkt true false true false = true ∧
    Oprichtingsafspraak.plaatsingDoorBank.werkt false false g s = true ∧ Oprichtingsafspraak.bijzondereVerplichting.moetInAkte = true ∧ Oprichtingsafspraak.andereVoorwaardenDanPubliek.moetInAkte = true ∧
    Oprichtingsafspraak.gewoon.moetInAkte = false := by cases g <;> cases s <;> decide

/-! ## Inbreng in natura beschrijven en waarderen (art. 2:94a en 2:94b) -/

/-- De beschrijving van wat wordt ingebracht of verkregen, met de verklaring van de accountant. -/
@[artikel "2:94a" 1, artikel "2:94a" 2, artikel "2:94b" 1, artikel "2:94b" 2, artikel "2:94c" 2, artikel "2:94c" 3]
structure Inbrengbeschrijving where
  /-- De dag waarop de toestand is beschreven. -/
  peildag : Dag
  /-- De methoden voldoen aan normen "die in het maatschappelijke verkeer als aanvaardbaar worden beschouwd", en de beschrijving noemt ze met de waarde. -/
  methodenAanvaardbaar : Bool := true
  doorAllenOndertekend : Bool := true
  /-- De reden van een ontbrekende handtekening is gemeld. -/
  redenGemeld : Bool := false
  /-- Wie de verklaring aflegde, en de waarde die er volgens hem ten minste is. -/
  verklaring : Option (Controleur × Nat) := none
  /-- De waarde is daarna aanzienlijk gedaald. -/
  aanzienlijkGedaald : Bool := false
  /-- Er is een tweede verklaring, met deze waarde. -/
  tweedeVerklaring : Option (Controleur × Nat) := none
  deriving DecidableEq, Repr

/-- Art. 2:94a lid 2: de accountant verklaart dat de waarde ten minste het vereiste bedrag is; na een aanzienlijke daling is een tweede verklaring nodig. -/
@[artikel "2:94a" 2]
def Inbrengbeschrijving.waardeVerklaard (i : Inbrengbeschrijving) (vereist_ : Nat) : Bool :=
  let genoeg (v : Option (Controleur × Nat)) := v.any fun (c, w) => c.bevoegd && decide (vereist_ ≤ w)
  genoeg i.verklaring && (!i.aanzienlijkGedaald || genoeg i.tweedeVerklaring)

/-- Art. 2:94a lid 1 en 2 en 2:94b lid 1 en 2: beschrijving en verklaring zijn in orde. De peildag ligt niet eerder dan zes maanden voor `ijkdag`: de oprichting, of daarna de dag waarop de aandelen worden genomen of
de bijstorting ingaat. Bij de oprichting tekenen alle oprichters; later mag een handtekening van een bestuurder met opgave van reden ontbreken. -/
@[artikel "2:94a" 1, artikel "2:94a" 2, artikel "2:94b" 1, artikel "2:94b" 2]
def Inbrengbeschrijving.voldoet (i : Inbrengbeschrijving) (bijOprichting : Bool) (ijkdag : Dag) (stortingsplicht : Nat) : Bool :=
  i.methodenAanvaardbaar && decide (ijkdag ≤ Kalender.maandenLater i.peildag 6) && (i.doorAllenOndertekend || (!bijOprichting && i.redenGemeld)) && i.waardeVerklaard stortingsplicht

/-- **Een pand van een ton inbrengen voor twee ton aandelen komt niet langs de accountant.** Een taxatie van zeven maanden oud is te oud, en stort de markt in, dan moet de accountant opnieuw kijken. Bij de oprichting moet
elke oprichter tekenen, later volstaat een uitleg. -/
theorem art2_94a_pand : let o := Datum.nr ⟨2026, 9, 1⟩
    let i : Inbrengbeschrijving := { peildag := Datum.nr ⟨2026, 3, 1⟩, verklaring := some (.registeraccountant, 100) }
    i.voldoet true o 100 = true ∧ i.voldoet true o 101 = false ∧ ({ i with peildag := Datum.nr ⟨2026, 2, 28⟩ } : Inbrengbeschrijving).voldoet true o 100 = false ∧
    ({ i with verklaring := some (.ander, 100) } : Inbrengbeschrijving).voldoet true o 100 = false ∧ ({ i with verklaring := none } : Inbrengbeschrijving).voldoet true o 0 = false ∧
    ({ i with aanzienlijkGedaald := true } : Inbrengbeschrijving).voldoet true o 100 = false ∧ ({ i with aanzienlijkGedaald := true, tweedeVerklaring := some (.registeraccountant, 100) } : Inbrengbeschrijving).voldoet true o 100 = true ∧
    ({ i with methodenAanvaardbaar := false } : Inbrengbeschrijving).voldoet true o 100 = false ∧ ({ i with doorAllenOndertekend := false, redenGemeld := true } : Inbrengbeschrijving).voldoet true o 100 = false ∧
    ({ i with doorAllenOndertekend := false, redenGemeld := true } : Inbrengbeschrijving).voldoet false o 100 = true ∧ ({ i with doorAllenOndertekend := false } : Inbrengbeschrijving).voldoet false o 100 = false := by decide +kernel

/-- Een inbreng waarvan de waarde al uit een andere bron blijkt (art. 2:94a lid 3). -/
@[artikel "2:94a" 3, artikel "2:94b" 3]
inductive Vrijgesteldeinbreng where
  /-- a: effecten of geldmarktinstrumenten, tegen de gewogen gemiddelde koers van de laatste drie maanden op een gereglementeerde markt. -/
  | effecten (notering : Notering) (gemiddeldeDrieMaanden : Bool)
  /-- b: gewaardeerd door een onafhankelijke deskundige met aanvaardbare methoden, op een dag hooguit zes maanden voor de inbreng. -/
  | deskundige (onafhankelijkEnDeskundig methodenAanvaardbaar : Bool) (gewaardeerdOp : Dag)
  /-- c: de waarde volgt uit de vastgestelde en gecontroleerde jaarrekening over het laatste boekjaar. -/
  | jaarrekening (laatsteBoekjaar gecontroleerd : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:94a lid 3 en 4: beschrijving en accountantsverklaring zijn niet nodig: de akte zegt het (na de oprichting: het bestuur besloot het, art. 2:94b lid 3), de inbreng valt onder een van de gevallen, en er is niets gebeurd waardoor de
waarde op de dag van inbreng "aanzienlijk zal zijn gewijzigd". -/
@[artikel "2:94a" 3, artikel "2:94a" 4, artikel "2:94b" 3]
def Vrijgesteldeinbreng.zonderVerklaring (v : Vrijgesteldeinbreng) (inAkteOfBesluit nieuweOmstandigheden : Bool) (inbreng : Dag) : Bool :=
  inAkteOfBesluit && !nieuweOmstandigheden && match v with
    | .effecten n g => n.beurs && g
    | .deskundige d m op => d && m && decide (inbreng ≤ Kalender.maandenLater op 6)
    | .jaarrekening l g => l && g

vereist WetOpHetFinancieelToezicht art "1:1" voor Vrijgesteldeinbreng.zonderVerklaring omdat "art. 2:94a lid 3 onder a: effecten en geldmarktinstrumenten"

/-- **Beursaandelen hoeven niet te worden getaxeerd, tenzij de koers net is ingestort.** Aandelen van een handelsfaciliteit buiten de beurs moeten dat wel. -/
theorem art2_94a_beurskoers : let d := Datum.nr ⟨2026, 9, 1⟩
    (Vrijgesteldeinbreng.effecten .gereglementeerdeMarkt true).zonderVerklaring true false d = true ∧ (Vrijgesteldeinbreng.effecten .gereglementeerdeMarkt true).zonderVerklaring true true d = false ∧
    (Vrijgesteldeinbreng.effecten .gereglementeerdeMarkt true).zonderVerklaring false false d = false ∧ (Vrijgesteldeinbreng.effecten .multilateraleHandelsfaciliteit true).zonderVerklaring true false d = false ∧
    (Vrijgesteldeinbreng.effecten .gereglementeerdeMarkt false).zonderVerklaring true false d = false ∧ (Vrijgesteldeinbreng.deskundige true true (Datum.nr ⟨2026, 3, 1⟩)).zonderVerklaring true false d = true ∧
    (Vrijgesteldeinbreng.deskundige true true (Datum.nr ⟨2026, 2, 28⟩)).zonderVerklaring true false d = false ∧ (Vrijgesteldeinbreng.deskundige false true d).zonderVerklaring true false d = false ∧
    (Vrijgesteldeinbreng.deskundige true false d).zonderVerklaring true false d = false ∧ (Vrijgesteldeinbreng.jaarrekening true true).zonderVerklaring true false d = true ∧
    (Vrijgesteldeinbreng.jaarrekening true false).zonderVerklaring true false d = false ∧ (Vrijgesteldeinbreng.jaarrekening false true).zonderVerklaring true false d = false := by decide +kernel

/-- Wat er bij een inbreng zonder accountant naar het handelsregister gaat. -/
@[artikel "2:94a" 5, artikel "2:94b" 4]
structure Registerverklaring where
  /-- Met omschrijving, waarde, methoden, en of de waarde de stortingsplicht haalt. -/
  volledig : Bool := true
  /-- De mededeling dat er geen nieuwe bijzondere omstandigheden zijn. -/
  geenNieuweOmstandigheden : Bool := true
  ondertekendOfReden : Bool := true
  neergelegd : Option Dag
  deriving DecidableEq, Repr

/-- De verklaring zegt wat zij moet zeggen en is getekend. -/
@[artikel "2:94a" 5, artikel "2:94b" 4]
def Registerverklaring.inhoudGoed (r : Registerverklaring) : Bool := r.volledig && r.geenNieuweOmstandigheden && r.ondertekendOfReden

/-- Art. 2:94a lid 5: bij de oprichting: een verklaring van de oprichters binnen een maand na de inbreng. -/
@[artikel "2:94a" 5]
def art2_94a_lid5_voldaan (r : Registerverklaring) (inbreng : Dag) : Bool := r.inhoudGoed && binnenTermijn inbreng (.maanden 1) r.neergelegd

/-- Art. 2:94b lid 4: na de oprichting: een aankondiging uiterlijk op de achtste dag voor de inbreng, en binnen een maand erna de verklaring dat er niets is veranderd. -/
@[artikel "2:94b" 4]
def art2_94b_lid4_voldaan (aankondiging achteraf : Registerverklaring) (inbreng : Dag) : Bool :=
  aankondiging.inhoudGoed && aankondiging.neergelegd.any (fun d => decide (d + 8 ≤ inbreng)) && achteraf.inhoudGoed && binnenTermijn inbreng (.maanden 1) achteraf.neergelegd

/-- Art. 2:94b lid 5: aandeelhouders verlangen alsnog een beschrijving met verklaring, bij een inbreng die op een deskundige of jaarrekening steunt: samen vijf procent van het kapitaal van voor de uitgifte, zowel op de dag van het besluit tot
uitgifte als bij het verzoek, en uiterlijk op de dag voor de inbreng. -/
@[artikel "2:94b" 5]
def art2_94b_lid5_alsnog (v : Vrijgesteldeinbreng) (kapitaalBijBesluit kapitaalBijVerzoek geplaatstBijBesluit : Nat) (verzocht inbreng : Dag) : Bool :=
  (match v with | .effecten .. => false | _ => true) && decide (geplaatstBijBesluit ≤ 20 * kapitaalBijBesluit ∧ geplaatstBijBesluit ≤ 20 * kapitaalBijVerzoek ∧ verzocht < inbreng)

/-- **Vijf procent van de aandeelhouders kan de accountant alsnog laten komen**, tot de dag voor de inbreng, en niet bij beursaandelen: daar spreekt de koers. Wie intussen aandelen verkocht en onder de vijf procent zakt, is zijn
stem kwijt. -/
theorem art2_94b_vijfProcent : let d := Datum.nr ⟨2026, 9, 1⟩; let j := Vrijgesteldeinbreng.jaarrekening true true
    art2_94b_lid5_alsnog j 5 5 100 (d - 1) d = true ∧ art2_94b_lid5_alsnog j 5 5 100 d d = false ∧ art2_94b_lid5_alsnog j 5 4 100 (d - 1) d = false ∧ art2_94b_lid5_alsnog j 4 5 100 (d - 1) d = false ∧
    art2_94b_lid5_alsnog (.effecten .gereglementeerdeMarkt true) 50 50 100 (d - 1) d = false ∧ art2_94b_lid5_alsnog (.deskundige true true d) 5 5 100 (d - 1) d = true ∧
    art2_94b_lid4_voldaan { neergelegd := some (d - 8) } { neergelegd := some (d + 30) } d = true ∧ art2_94b_lid4_voldaan { neergelegd := some (d - 7) } { neergelegd := some (d + 30) } d = false ∧
    art2_94b_lid4_voldaan { neergelegd := some (d - 8) } { neergelegd := some (d + 31) } d = false ∧ art2_94b_lid4_voldaan { neergelegd := none } { neergelegd := some d } d = false ∧
    art2_94a_lid5_voldaan { neergelegd := some (d + 30) } d = true ∧ art2_94a_lid5_voldaan { neergelegd := some (d + 30), geenNieuweOmstandigheden := false } d = false ∧
    art2_94a_lid5_voldaan { neergelegd := some d, volledig := false } d = false ∧ art2_94a_lid5_voldaan { neergelegd := some d, ondertekendOfReden := false } d = false ∧
    art2_94b_lid4_voldaan { neergelegd := some (d - 8), volledig := false } { neergelegd := some d } d = false ∧ art2_94b_lid4_voldaan { neergelegd := some (d - 8) } { neergelegd := some d, volledig := false } d = false := by
  decide +kernel

/-! ## Inbreng binnen een concern (art. 2:94a lid 6–8) -/

/-- Een rechtspersoon die alle uit te geven aandelen neemt, alleen of met andere, tegen inbreng in natura. -/
@[artikel "2:94a" 6]
structure Inbrenger where
  /-- b: titel 9 of Richtlijn 2013/34/EU geldt voor zijn jaarrekening. -/
  jaarrekeningVolgensTitel9 : Bool := true
  /-- Het nominale bedrag van de aandelen die hij neemt. -/
  nominaal : Nat
  /-- c: niet uitkeerbare reserves. -/
  nietUitkeerbareReserves : Nat
  /-- d: het bedrag dat hij toezegt voor schulden van de nv aan derden. -/
  toegezegd : Nat
  /-- e: de balansdag van zijn laatst vastgestelde, gedeponeerde balans met accountantsverklaring. -/
  gedeponeerdeBalans : Option Dag
  /-- f: de reserve die hij afzondert, uit reserves waarvan de aard dat toelaat. -/
  afgezonderd : Nat
  /-- g: opgave van zijn toezegging aan het handelsregister. -/
  toezeggingOpgegeven : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:94a lid 6 onder b–g: deze inbrenger voldoet. -/
@[artikel "2:94a" 6]
def Inbrenger.voldoet (i : Inbrenger) (inbreng : Dag) : Bool :=
  i.jaarrekeningVolgensTitel9 && decide (i.nominaal ≤ i.nietUitkeerbareReserves ∧ i.nominaal ≤ i.toegezegd ∧ i.nominaal ≤ i.afgezonderd) && i.gedeponeerdeBalans.any (fun d => decide (inbreng < Kalender.maandenLater d 18)) &&
    i.toezeggingOpgegeven

/-- Art. 2:94a lid 6 en 2:94b lid 6: beschrijving en accountantsverklaring zijn niet nodig: alle oprichters (later: alle aandeelhouders) besloten ervan af te zien, dat is opgegeven aan het handelsregister, alle aandelen gaan naar deze
inbrengers en elk van hen voldoet. -/
@[artikel "2:94a" 6, artikel "2:94b" 6]
def concernvrijstelling (allenZienAf besluitOpgegeven allenInNatura : Bool) (inbrengers : List Inbrenger) (inbreng : Dag) : Bool :=
  allenZienAf && besluitOpgegeven && allenInNatura && !inbrengers.isEmpty && inbrengers.all (·.voldoet inbreng)

/-- Art. 2:94a lid 6 onder d en lid 7: het tijdvak tot een jaar nadat de jaarrekening over het boekjaar van de inbreng is gedeponeerd. De inbrenger mag zijn aandelen zolang niet verkopen. `none`: nog niet gedeponeerd. -/
@[artikel "2:94a" 6, artikel "2:94a" 7]
def art2_94a_lid7_magVervreemden (gedeponeerd : Option Dag) (op : Dag) : Bool := gedeponeerd.any fun d => decide (Kalender.jarenLater d 1 < op)

/-- Art. 2:94a lid 7: de reserve die hij op deze dag moet aanhouden: het hele bedrag tot twee jaar na dat tijdvak, daarna wat aan opgegeven vorderingen openstaat; betalingen gaan er steeds af. -/
@[artikel "2:94a" 7]
def art2_94a_lid7_reserve (oorspronkelijk betaald openstaand : Nat) (gedeponeerd : Option Dag) (op : Dag) : Nat :=
  let rest := oorspronkelijk - betaald
  if gedeponeerd.any fun d => decide (Kalender.jarenLater d 3 < op) then min rest openstaand else rest

/-- Een vordering van een schuldeiser op de nv waarvoor de inbrengers instaan. -/
@[artikel "2:94a" 6]
structure Concernvordering where
  ontstaan : Dag
  /-- De dag waarop zij schriftelijk bij een van de inbrengers is opgegeven. -/
  opgegeven : Option Dag
  nvKanBetalen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:94a lid 6 onder d: de inbrenger moet voor de schuld geld ter beschikking stellen: zij ontstond tussen de plaatsing en een jaar na het deponeren, de nv betaalt niet, en zij is binnen twee jaar na het deponeren opgegeven. -/
@[artikel "2:94a" 6]
def Concernvordering.gedekt (v : Concernvordering) (geplaatst gedeponeerd : Dag) : Bool :=
  !v.nvKanBetalen && decide (geplaatst ≤ v.ontstaan ∧ v.ontstaan ≤ Kalender.jarenLater gedeponeerd 1) && v.opgegeven.any (· ≤ Kalender.jarenLater gedeponeerd 2)

/-- Wat er onder het bewind over deze vorderingen kan (art. 2:94a lid 8). -/
@[artikel "2:94a" 8]
inductive Concernbewind where
  /-- Een verzoek om bewind bij de kantonrechter van de woonplaats van de nv. -/
  | instellen (doorInbrengerOfSchuldeiser : Bool)
  /-- Een schuldeiser verrekent met een schuld aan een inbrenger. -/
  | verrekenen (t : Tegenvordering)
  /-- Een derde verhaalt zich op de vordering vrij van het bewind. -/
  | uitwinnenVrijVanLast (schuldDoorBewindvoerderGemaakt : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:94a lid 8: dit is mogelijk. -/
@[artikel "2:94a" 8]
def Concernbewind.mogelijk : Concernbewind → Bool
  | .instellen b => b
  | .verrekenen _ => false
  | .uitwinnenVrijVanLast b => b

vereist Faillissementswet voor Concernbewind.mogelijk omdat "art. 2:94a lid 8: verificatie van vorderingen en vereffening, van overeenkomstige toepassing"

/-- **Een moeder kan zonder accountant inbrengen, maar staat dan wel in voor de schulden van haar dochter.** Haar balans mag nog geen achttien maanden oud zijn, en één euro te weinig reserve is te weinig. -/
theorem art2_94a_moeder : let d := Datum.nr ⟨2026, 9, 1⟩
    let m : Inbrenger := { nominaal := 100, nietUitkeerbareReserves := 100, toegezegd := 100, gedeponeerdeBalans := some (Datum.nr ⟨2025, 3, 2⟩), afgezonderd := 100 }
    concernvrijstelling true true true [m] d = true ∧ concernvrijstelling true true true [m, { m with toegezegd := 99 }] d = false ∧ concernvrijstelling true true true [{ m with nietUitkeerbareReserves := 99 }] d = false ∧
    concernvrijstelling true true true [{ m with afgezonderd := 99 }] d = false ∧ concernvrijstelling true true true [{ m with gedeponeerdeBalans := some (Datum.nr ⟨2025, 3, 1⟩) }] d = false ∧
    concernvrijstelling true true true [{ m with gedeponeerdeBalans := none }] d = false ∧ concernvrijstelling false true true [m] d = false ∧ concernvrijstelling true false true [m] d = false ∧ concernvrijstelling true true false [m] d = false ∧
    concernvrijstelling true true true [] d = false ∧ concernvrijstelling true true true [{ m with jaarrekeningVolgensTitel9 := false }] d = false ∧ concernvrijstelling true true true [{ m with toezeggingOpgegeven := false }] d = false := by
  decide +kernel

/-- **Drie jaar nadat de jaarrekening is gedeponeerd, komt de reserve vrij, behalve voor wat nog openstaat.** De aandelen kan de moeder al na een jaar verkopen. Een schuldeiser heeft twee jaar om zich te melden. -/
theorem art2_94a_nasleep (t : Tegenvordering) : let p := Datum.nr ⟨2025, 9, 1⟩; let g := Datum.nr ⟨2026, 6, 1⟩
    art2_94a_lid7_magVervreemden (some g) (Datum.nr ⟨2027, 6, 1⟩) = false ∧ art2_94a_lid7_magVervreemden (some g) (Datum.nr ⟨2027, 6, 2⟩) = true ∧ art2_94a_lid7_magVervreemden none (Datum.nr ⟨2040, 1, 1⟩) = false ∧
    art2_94a_lid7_reserve 100 30 10 (some g) (Datum.nr ⟨2029, 6, 1⟩) = 70 ∧ art2_94a_lid7_reserve 100 30 10 (some g) (Datum.nr ⟨2029, 6, 2⟩) = 10 ∧ art2_94a_lid7_reserve 100 30 90 (some g) (Datum.nr ⟨2029, 6, 2⟩) = 70 ∧
    art2_94a_lid7_reserve 100 30 10 none (Datum.nr ⟨2040, 1, 1⟩) = 70 ∧ ({ ontstaan := Datum.nr ⟨2027, 6, 1⟩, opgegeven := some (Datum.nr ⟨2028, 6, 1⟩) } : Concernvordering).gedekt p g = true ∧
    ({ ontstaan := Datum.nr ⟨2027, 6, 2⟩, opgegeven := some (Datum.nr ⟨2028, 6, 1⟩) } : Concernvordering).gedekt p g = false ∧ ({ ontstaan := p, opgegeven := some (Datum.nr ⟨2028, 6, 2⟩) } : Concernvordering).gedekt p g = false ∧
    ({ ontstaan := p, opgegeven := some g } : Concernvordering).gedekt p g = true ∧ ({ ontstaan := p - 1, opgegeven := some g } : Concernvordering).gedekt p g = false ∧ ({ ontstaan := p, opgegeven := none } : Concernvordering).gedekt p g = false ∧
    ({ ontstaan := p, opgegeven := some g, nvKanBetalen := true } : Concernvordering).gedekt p g = false ∧ (Concernbewind.verrekenen t).mogelijk = false ∧ (Concernbewind.instellen false).mogelijk = false ∧
    (Concernbewind.uitwinnenVrijVanLast true).mogelijk = true ∧ (Concernbewind.uitwinnenVrijVanLast false).mogelijk = false := by
  simp only [Concernbewind.mogelijk]; decide +kernel

/-- Art. 2:94b lid 8: het artikel geldt niet voor deze inbreng: aandelen, certificaten of daarin converteerbare rechten van een andere rechtspersoon waarop de nv een openbaar bod deed, als ten minste een deel ervan in ruime zin is genoteerd. -/
@[artikel "2:94b" 8]
def art2_94b_lid8_openbaarBod (effectenVanAnder bodUitgebracht : Bool) (n : Notering) : Bool := effectenVanAnder && bodUitgebracht && n.ruim

/-- Art. 2:94b lid 7: de accountantsverklaring ligt met de namen van de inbrengers en het gestorte bedrag bij het handelsregister, binnen acht dagen nadat de aandelen zijn genomen of de bijstorting opeisbaar werd. -/
@[artikel "2:94b" 7]
def art2_94b_lid7_opTijd (genomenOfOpeisbaar : Dag) (metNamenEnBedrag : Bool) (neergelegd : Option Dag) : Bool := metNamenEnBedrag && binnenTermijn genomenOfOpeisbaar (.dagen 8) neergelegd

/-- **Bij een overname met eigen aandelen hoeft niemand duizenden pakketjes te taxeren.** Ook een doelwit aan een beurs in New York telt; een doelwit zonder notering niet. -/
theorem art2_94b_overname : art2_94b_lid8_openbaarBod true true .vergelijkbaarBuitenEU = true ∧ art2_94b_lid8_openbaarBod true true .geen = false ∧ art2_94b_lid8_openbaarBod true false .gereglementeerdeMarkt = false ∧
    art2_94b_lid8_openbaarBod false true .gereglementeerdeMarkt = false ∧
    art2_94b_lid7_opTijd 100 true (some 108) = true ∧ art2_94b_lid7_opTijd 100 true (some 115) = false ∧ art2_94b_lid7_opTijd 100 false (some 100) = false := by decide +kernel

/-! ## Kopen van een oprichter (art. 2:94c) -/

/-- Een aankoop door de nv kort na de oprichting. -/
@[artikel "2:94c" 1, artikel "2:94c" 7]
structure Oprichterstransactie where
  /-- De goederen waren op of na een dag een jaar voor de oprichting van een oprichter. -/
  vanOprichter : Bool := true
  ingeschreven : Dag
  verricht : Dag
  goedgekeurdDoorAV : Bool := false
  /-- De beschrijving van lid 2 met de verklaring van lid 3. -/
  beschrijving : Option Inbrengbeschrijving := none
  /-- Lid 4: een van de gevallen van art. 2:94a lid 3 met een besluit van het bestuur: dan is de verklaring niet nodig. -/
  vrijgesteld : Bool := false
  /-- Lid 7: veiling of beurs, gewone bedrijfsuitoefening, al een verklaring volgens art. 2:94a lid 2, fusie of splitsing. -/
  uitgezonderd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:94c lid 2 en 3: de beschrijving is in orde: de toestand op een dag vanaf de oprichting, en een verklaring dat de goederen ten minste evenveel waard zijn als de tegenprestatie. -/
@[artikel "2:94c" 2, artikel "2:94c" 3]
def Inbrengbeschrijving.voldoetNaOprichting (i : Inbrengbeschrijving) (oprichting : Dag) (tegenprestatie : Nat) : Bool :=
  i.methodenAanvaardbaar && decide (oprichting ≤ i.peildag) && (i.doorAllenOndertekend || i.redenGemeld) && i.waardeVerklaard tegenprestatie

/-- Art. 2:94c lid 1, 4 en 7: hoe de aankoop ervoor staat. Zonder goedkeuring van de algemene vergadering of zonder verklaring is zij vernietigbaar ten behoeve van de nv, als zij binnen twee jaar na de inschrijving is gedaan. -/
@[artikel "2:94c" 1, artikel "2:94c" 4, artikel "2:94c" 7]
def Oprichterstransactie.geldigheid (t : Oprichterstransactie) (oprichting : Dag) (tegenprestatie : Nat) : Geldigheid :=
  let verklaring := t.vrijgesteld || t.beschrijving.any (·.voldoetNaOprichting oprichting tegenprestatie)
  if t.vanOprichter && !t.uitgezonderd && decide (t.verricht < Kalender.jarenLater t.ingeschreven 2) && !(t.goedgekeurdDoorAV && verklaring) then .vernietigbaar else .geldig

/-- Art. 2:94c lid 6: de verklaring ligt binnen acht dagen na de transactie, of na een latere goedkeuring, bij het handelsregister. -/
@[artikel "2:94c" 6]
def art2_94c_lid6_opTijd (verricht : Dag) (goedgekeurdAchteraf : Option Dag) (neergelegd : Option Dag) : Bool := binnenTermijn (goedgekeurdAchteraf.getD verricht) (.dagen 8) neergelegd

/-- **De regels over inbreng zijn niet te omzeilen door eerst geld te storten en daarna je oude auto aan de nv te verkopen.** Twee jaar lang kan de nv zo'n koop vernietigen als de vergadering of de accountant er niet naar keek. -/
theorem art2_94c_oudeAuto : let o := Datum.nr ⟨2025, 3, 1⟩
    let t : Oprichterstransactie := { ingeschreven := o + 5, verricht := o + 300 }
    let goed : Inbrengbeschrijving := { peildag := o, verklaring := some (.registeraccountant, 100) }
    t.geldigheid o 100 = .vernietigbaar ∧ ({ t with goedgekeurdDoorAV := true, beschrijving := some goed } : Oprichterstransactie).geldigheid o 100 = .geldig ∧
    ({ t with goedgekeurdDoorAV := true, beschrijving := some goed } : Oprichterstransactie).geldigheid o 101 = .vernietigbaar ∧ ({ t with beschrijving := some goed } : Oprichterstransactie).geldigheid o 100 = .vernietigbaar ∧
    ({ t with goedgekeurdDoorAV := true } : Oprichterstransactie).geldigheid o 100 = .vernietigbaar ∧ ({ t with goedgekeurdDoorAV := true, vrijgesteld := true } : Oprichterstransactie).geldigheid o 100 = .geldig ∧
    ({ t with goedgekeurdDoorAV := true, beschrijving := some { goed with peildag := o - 1 } } : Oprichterstransactie).geldigheid o 100 = .vernietigbaar ∧
    ({ t with goedgekeurdDoorAV := true, beschrijving := some { goed with methodenAanvaardbaar := false } } : Oprichterstransactie).geldigheid o 100 = .vernietigbaar ∧
    ({ t with goedgekeurdDoorAV := true, beschrijving := some { goed with doorAllenOndertekend := false } } : Oprichterstransactie).geldigheid o 100 = .vernietigbaar ∧
    ({ t with goedgekeurdDoorAV := true, beschrijving := some { goed with doorAllenOndertekend := false, redenGemeld := true } } : Oprichterstransactie).geldigheid o 100 = .geldig ∧
    ({ t with verricht := Datum.nr ⟨2027, 3, 6⟩ } : Oprichterstransactie).geldigheid o 100 = .geldig ∧ ({ t with verricht := Datum.nr ⟨2027, 3, 5⟩ } : Oprichterstransactie).geldigheid o 100 = .vernietigbaar ∧
    ({ t with vanOprichter := false } : Oprichterstransactie).geldigheid o 100 = .geldig ∧ ({ t with uitgezonderd := true } : Oprichterstransactie).geldigheid o 100 = .geldig ∧
    art2_94c_lid6_opTijd o (some (o + 60)) (some (o + 65)) = true ∧ art2_94c_lid6_opTijd o none (some (o + 65)) = false := by decide +kernel

/-! ## Grenzen -/

/-- **Een dag te laat bij het handelsregister is te laat, en 4,8 procent is geen vijf.** -/
theorem art2_94_dagTeLaat : let d := Datum.nr ⟨2026, 9, 1⟩; let j := Vrijgesteldeinbreng.jaarrekening true true
    art2_94a_lid5_voldaan { neergelegd := some (d + 31) } d = false ∧ art2_94b_lid7_opTijd d true (some (d + 8)) = true ∧ art2_94b_lid7_opTijd d true (some (d + 9)) = false ∧ art2_94c_lid6_opTijd d none (some (d + 8)) = true ∧ art2_94c_lid6_opTijd d none (some (d + 9)) = false ∧
    art2_94b_lid5_alsnog j 48 50 1000 (d - 1) d = false ∧ art2_94b_lid5_alsnog j 50 48 1000 (d - 1) d = false ∧ art2_94b_lid5_alsnog j 50 50 1000 (d - 1) d = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
