import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Bedenktijd
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OneerlijkeHandelspraktijken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.AannemingVanWerk

/-!
# Burgerlijk Wetboek Boek 7, titel 1A: gebruik in deeltijd, vakantieproducten, bijstand bij verhandelen en uitwisseling (art. 7:50a–7:50i)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De informatiemodellen en het ontbindingsformulier staan in de bijlagen I–V bij Richtlijn 2008/122/EG. Of een termijn die in een weekend of op een feestdag afloopt nog doorloopt, bepaalt Verordening (EEG, Euratom) nr. 1182/71 (art. 7:50i lid 1).
Die is nog niet uitgewerkt; `verschuif` geeft de dag die zij aanwijst, en is standaard de dag zelf. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater jarenLater)

/-! ## Welke overeenkomsten (art. 7:50a en 7:50i lid 4) -/

/-- De vier overeenkomsten van titel 1A (art. 7:50a onder c–f). -/
@[artikel "7:50a"]
inductive Deeltijdsoort where
  /-- c -/ | gebruikInDeeltijd
  /-- d -/ | vakantieproduct
  /-- e -/ | bijstandBijVerhandelen
  /-- f -/ | uitwisseling
  deriving DecidableEq, Repr

/-- Wat de consument krijgt (art. 7:50a onder c–f). -/
@[artikel "7:50a"]
inductive Deeltijdinhoud where
  /-- c: overnachtingsaccommodaties gebruiken, voor zoveel verblijfsperioden. -/
  | accommodatie (perioden : Nat)
  /-- d: korting of andere voordelen bij accommodatie. `hoofdzakelijk`: dat is de hoofdzaak. -/
  | voordelen (hoofdzakelijk : Bool)
  /-- e: hulp bij het overnemen of overdragen van een recht van gebruik in deeltijd of een vakantieproduct van lange duur. -/
  | hulpBijVerhandelen
  /-- f: toetreden tot een systeem om zijn verblijf te ruilen. -/
  | ruilsysteem
  deriving DecidableEq, Repr

/-- Een overeenkomst die onder titel 1A kan vallen. -/
@[artikel "7:50a", artikel "7:50i" 4]
structure Deeltijdovereenkomst where
  consument : Partij := ⟨true, false⟩
  handelaar : Partij := ⟨false, true⟩
  /-- Onder b: hij treedt op in naam van of ten behoeve van een handelaar. -/
  voorHandelaar : Bool := false
  inhoud : Deeltijdinhoud
  tegenVergoeding : Bool := true
  gesloten : Dag
  /-- De laatste dag van de overeenkomst, met elke verlenging die zij mogelijk maakt; `none`: onbepaalde tijd. -/
  laatsteDag : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:50a onder c en d: "een duur van meer dan een jaar, met inbegrip van elke bepaling die een verlenging mogelijk maakt". -/
@[artikel "7:50a"]
def Deeltijdovereenkomst.langerDanJaar (o : Deeltijdovereenkomst) : Bool := o.laatsteDag.all (jarenLater o.gesloten 1 < ·)

/-- Art. 7:50a en 7:50i lid 4: onder welke omschrijving valt de overeenkomst? Alleen tussen een handelaar en een consument, en tegen vergoeding. -/
@[artikel "7:50a", artikel "7:50i" 4]
def Deeltijdovereenkomst.soort (o : Deeltijdovereenkomst) : Option Deeltijdsoort :=
  if !(o.consument.consument && o.handelaar.handelaar o.voorHandelaar && o.tegenVergoeding) then none else match o.inhoud with
  | .accommodatie n => if o.langerDanJaar && decide (1 < n) then some .gebruikInDeeltijd else none
  | .voordelen h => if o.langerDanJaar && h then some .vakantieproduct else none
  | .hulpBijVerhandelen => some .bijstandBijVerhandelen
  | .ruilsysteem => some .uitwisseling

/-- **Een vakantiehuisje voor één week is geen timeshare, twee zomers wel, ook als het contract na een jaar "alleen" kan worden verlengd.** Een kortingskaart voor precies een jaar valt erbuiten; een ruilsysteem hoeft niet langer dan een jaar te duren. -/
theorem art7_50a_huisje : let d := Datum.nr ⟨2026, 6, 1⟩; let o (i : Deeltijdinhoud) (l : Option Dag) : Deeltijdovereenkomst := { inhoud := i, gesloten := d, laatsteDag := l }
    (o (.accommodatie 1) none).soort = none ∧ (o (.accommodatie 2) none).soort = some .gebruikInDeeltijd ∧ (o (.accommodatie 2) (some (Datum.nr ⟨2027, 6, 1⟩))).soort = none ∧ (o (.accommodatie 2) (some (Datum.nr ⟨2027, 6, 2⟩))).soort = some .gebruikInDeeltijd ∧
    (o (.voordelen true) (some (Datum.nr ⟨2027, 6, 1⟩))).soort = none ∧ (o (.voordelen true) none).soort = some .vakantieproduct ∧ (o (.voordelen false) none).soort = none ∧ (o .ruilsysteem (some d)).soort = some .uitwisseling ∧
    (o .hulpBijVerhandelen (some d)).soort = some .bijstandBijVerhandelen := by decide +kernel

/-- **Tussen twee bedrijven of twee particulieren geldt de titel nooit, en gratis hulp bij doorverkoop valt er ook buiten.** Wie namens een handelaar optreedt, is wel handelaar. -/
theorem art7_50a_partijen (o : Deeltijdovereenkomst) (h : o.consument.inBeroepOfBedrijf = true ∨ (o.handelaar.inBeroepOfBedrijf = false ∧ o.voorHandelaar = false) ∨ o.tegenVergoeding = false) : o.soort = none ∧
    ({ inhoud := .ruilsysteem, gesloten := 1, handelaar := ⟨true, false⟩, voorHandelaar := true } : Deeltijdovereenkomst).soort = some .uitwisseling := by
  refine ⟨?_, rfl⟩
  rcases h with h | ⟨h, h'⟩ | h <;> simp_all [Deeltijdovereenkomst.soort, Partij.consument, Partij.handelaar]

/-- Een bepaling van art. 7:50b–7:50f: de letter, het lid en, bij art. 7:50e lid 2, het onderdeel. -/
@[artikel "7:50g" 1, artikel "7:50h"]
structure Deeltijdbepaling where
  letter : Char
  lid : Nat
  onderdeel : Option Char := none
  deriving DecidableEq, Repr

/-- Art. 7:50g lid 1 en 7:50h: geldt deze bepaling van art. 7:50b–7:50f ook voor deze soort? Voor een vakantieproduct alles. Voor bijstand en uitwisseling niet het verbod om de overeenkomst een investering te noemen (7:50b lid 6), en van art. 7:50e lid 2 alleen onderdeel c. -/
@[artikel "7:50g" 1, artikel "7:50h"]
def Deeltijdsoort.regelGeldt (s : Deeltijdsoort) (b : Deeltijdbepaling) : Bool := match s with
  | .gebruikInDeeltijd | .vakantieproduct => true
  | .bijstandBijVerhandelen | .uitwisseling => !(b.letter == 'b' && b.lid == 6) && !(b.letter == 'e' && b.lid == 2 && b.onderdeel != some 'c')

/-- **Wie helpt bij doorverkoop of ruil, heeft bijna dezelfde plichten als wie de timeshare verkoopt.** Alleen het verbod op "investering" en het vervallen van andere contracten dan het krediet gelden niet. -/
theorem art7_50h_regels : [Deeltijdbepaling.mk 'b' 5 none, ⟨'b', 6, none⟩, ⟨'b', 7, none⟩, ⟨'c', 6, none⟩, ⟨'e', 1, none⟩, ⟨'e', 2, some 'a'⟩, ⟨'e', 2, some 'b'⟩, ⟨'e', 2, some 'c'⟩, ⟨'f', 2, none⟩].map Deeltijdsoort.uitwisseling.regelGeldt =
    [true, false, true, true, true, false, false, true, true] ∧ ∀ b, Deeltijdsoort.uitwisseling.regelGeldt b = Deeltijdsoort.bijstandBijVerhandelen.regelGeldt b ∧ Deeltijdsoort.vakantieproduct.regelGeldt b = true := ⟨by decide, fun _ => ⟨rfl, rfl⟩⟩

/-! ## Informatie vooraf (art. 7:50b en 7:50c) -/

/-- De bijlagen bij Richtlijn 2008/122/EG met een model voor de informatie. -/
@[artikel "7:50b" 1, artikel "7:50g" 1, artikel "7:50h"]
inductive Deeltijdbijlage where
  | I | II | III | IV
  deriving DecidableEq, Repr

/-- Welk model bij welke overeenkomst hoort. -/
@[artikel "7:50b" 1, artikel "7:50g" 1, artikel "7:50h"]
def Deeltijdsoort.bijlage : Deeltijdsoort → Deeltijdbijlage
  | .gebruikInDeeltijd => .I
  | .vakantieproduct => .II
  | .bijstandBijVerhandelen => .III
  | .uitwisseling => .IV

/-- De taal van de informatie of de overeenkomst (art. 7:50b lid 2 en 7:50c lid 2). -/
@[artikel "7:50b" 2, artikel "7:50c" 2]
structure Deeltijdtaal where
  doorConsumentGekozen : Bool := true
  /-- Een taal van de staat waar hij woont. -/
  vanWoonstaat : Bool := false
  /-- Een taal van de staat waarvan hij de nationaliteit heeft. -/
  vanNationaliteit : Bool := false
  officieelInUnieOfEER : Bool := true
  deriving DecidableEq, Repr

@[artikel "7:50b" 2, artikel "7:50c" 2]
def Deeltijdtaal.voldoet (t : Deeltijdtaal) : Bool := t.doorConsumentGekozen && (t.vanWoonstaat || t.vanNationaliteit) && t.officieelInUnieOfEER

/-- De informatie die de handelaar vooraf geeft (art. 7:50b lid 1 en 2). -/
@[artikel "7:50b" 1, artikel "7:50b" 2]
structure Deeltijdinformatie where
  geruimeTijdVooraf : Bool := true
  kosteloos : Bool := true
  duidelijkEnBegrijpelijk : Bool := true
  nauwkeurigEnToereikend : Bool := true
  model : Deeltijdbijlage
  /-- Op een duurzame gegevensdrager (art. 7:50a onder h), gemakkelijk toegankelijk. -/
  toegankelijkeDuurzameDrager : Bool := true
  taal : Deeltijdtaal := { vanWoonstaat := true }
  deriving DecidableEq, Repr

/-- Art. 7:50b lid 1: voldoet de informatie aan de eisen van dat lid? Alleen dit lid telt voor de verlenging van de bedenktijd (art. 7:50d lid 2). -/
@[artikel "7:50b" 1, artikel "7:50g" 1, artikel "7:50h"]
def Deeltijdinformatie.voldoetLid1 (i : Deeltijdinformatie) (s : Deeltijdsoort) : Bool :=
  i.geruimeTijdVooraf && i.kosteloos && i.duidelijkEnBegrijpelijk && i.nauwkeurigEnToereikend && i.model == s.bijlage && i.toegankelijkeDuurzameDrager

/-- Wat de handelaar bij de verkoop deed (art. 7:50b). -/
@[artikel "7:50b" 1, artikel "7:50b" 3, artikel "7:50b" 4, artikel "7:50b" 5, artikel "7:50b" 6]
structure Deeltijdverkoop where
  informatie : Deeltijdinformatie
  /-- Lid 3: er is reclame gemaakt; `some`: of die zegt dat en waar de informatie verkrijgbaar is. -/
  reclameNoemtInformatie : Option Bool := none
  /-- Lid 4 en 5: er was een promotie- of verkoopevenement; `some`: of de uitnodiging het commerciële doel duidelijk noemt, en of de informatie er steeds beschikbaar was. -/
  evenement : Option (Bool × Bool) := none
  alsInvesteringAangeduid : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:50b lid 1–6: houdt de handelaar zich aan het artikel? -/
@[artikel "7:50b" 1, artikel "7:50b" 2, artikel "7:50b" 3, artikel "7:50b" 4, artikel "7:50b" 5, artikel "7:50b" 6]
def Deeltijdverkoop.voldoet (v : Deeltijdverkoop) (s : Deeltijdsoort) : Bool :=
  v.informatie.voldoetLid1 s && v.informatie.taal.voldoet && v.reclameNoemtInformatie.all id && v.evenement.all (fun (doel, steeds) => doel && steeds) && !(v.alsInvesteringAangeduid && s.regelGeldt ⟨'b', 6, none⟩)

/-- Art. 7:50b lid 7: is de handelspraktijk oneerlijk (art. 6:193b)? Schending van dit artikel is dat vanzelf; daarnaast blijven de gewone gronden bestaan. -/
@[artikel "7:50b" 7]
def Deeltijdverkoop.oneerlijk (v : Deeltijdverkoop) (s : Deeltijdsoort) (andereGronden : List Oneerlijkheidsgrond := []) : Bool := !v.voldoet s || andereGronden.any (·.oneerlijk)

/-- **"Een investering in uw vakantie" mag niet bij timeshare, en is bij een ruilsysteem niet door dit artikel verboden.** Een gratis lunch waar pas ter plaatse blijkt dat er wordt verkocht, is altijd oneerlijk. -/
theorem art7_50b_investering : let v (m : Deeltijdbijlage) : Deeltijdverkoop := { informatie := { model := m } }
    (v .I).oneerlijk .gebruikInDeeltijd = false ∧ { v .I with alsInvesteringAangeduid := true }.oneerlijk .gebruikInDeeltijd = true ∧ { v .II with alsInvesteringAangeduid := true }.oneerlijk .vakantieproduct = true ∧
    { v .IV with alsInvesteringAangeduid := true }.oneerlijk .uitwisseling = false ∧ { v .III with alsInvesteringAangeduid := true }.oneerlijk .bijstandBijVerhandelen = false ∧ { v .I with evenement := some (false, true) }.oneerlijk .gebruikInDeeltijd = true ∧
    { v .I with evenement := some (true, false) }.oneerlijk .gebruikInDeeltijd = true ∧ { v .I with reclameNoemtInformatie := some false }.oneerlijk .gebruikInDeeltijd = true ∧ (v .I).oneerlijk .vakantieproduct = true ∧ (v .III).oneerlijk .uitwisseling = true ∧
    (v .I).oneerlijk .gebruikInDeeltijd [.zwarteLijst .aa_valseBeoordelingen] = true := by decide

/-- **De handelaar mag niet zelf Engels kiezen voor een Nederlander in Nederland.** Een Duitser die hier woont, kan Nederlands of Duits vragen; een taal zonder officiële status in de Unie of de EER hoeft niet. -/
theorem art7_50b_taal (k w n : Bool) : ({ doorConsumentGekozen := k } : Deeltijdtaal).voldoet = false ∧ ({ vanNationaliteit := true } : Deeltijdtaal).voldoet = true ∧ ({ vanWoonstaat := true } : Deeltijdtaal).voldoet = true ∧
    ({ doorConsumentGekozen := false, vanWoonstaat := w, vanNationaliteit := n } : Deeltijdtaal).voldoet = false ∧ ({ vanWoonstaat := w, vanNationaliteit := n, officieelInUnieOfEER := false } : Deeltijdtaal).voldoet = false := by
  cases k <;> cases w <;> cases n <;> decide

/-- Een wijziging van de informatie (art. 7:50c lid 4 en 5). -/
@[artikel "7:50c" 4, artikel "7:50c" 5]
structure Deeltijdwijziging where
  uitdrukkelijkOvereengekomen : Bool := false
  /-- Ongewone en onvoorzienbare omstandigheden buiten de macht van de handelaar, met gevolgen die hij ook met alle zorg niet kon vermijden. -/
  overmachtHandelaar : Bool := false
  /-- Lid 5: uitdrukkelijk in de overeenkomst vermeld. -/
  vermeld : Bool := true
  /-- Lid 5: vóór het sluiten meegedeeld op een toegankelijke duurzame gegevensdrager. -/
  voorafMeegedeeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:50c lid 4 en 5: geldt de gewijzigde informatie? Anders blijft wat vooraf is verteld deel van de overeenkomst. -/
@[artikel "7:50c" 4, artikel "7:50c" 5]
def Deeltijdwijziging.geldt (w : Deeltijdwijziging) : Bool := (w.uitdrukkelijkOvereengekomen || w.overmachtHandelaar) && w.vermeld && w.voorafMeegedeeld

/-- De overeenkomst op papier (art. 7:50c). -/
@[artikel "7:50c" 1, artikel "7:50c" 2, artikel "7:50c" 3, artikel "7:50c" 6, artikel "7:50c" 7, artikel "7:50c" 8]
structure Deeltijdakte where
  /-- Lid 1: schriftelijk, op een duurzame gegevensdrager. -/
  schriftelijkOpDuurzameDrager : Bool := true
  ondertekend : Bool := true
  taal : Deeltijdtaal := { vanWoonstaat := true }
  /-- Lid 3. -/
  identiteitEnVerblijfplaats : Bool := true
  datumEnPlaats : Bool := true
  /-- Lid 6: het afzonderlijke ontbindingsformulier van bijlage V. -/
  ontbindingsformulier : Bool := true
  /-- Lid 7: vooraf uitdrukkelijk gewezen op het recht van ontbinding, de termijn en het verbod van vooruitbetaling. -/
  gewezenOpOntbinding : Bool := true
  /-- Lid 7: de consument ondertekende die bepalingen apart. -/
  afzonderlijkOndertekend : Bool := true
  /-- Lid 8. -/
  terHandGesteld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:50c: voldoet de handelaar aan alle eisen aan de akte? -/
@[artikel "7:50c" 1, artikel "7:50c" 2, artikel "7:50c" 3, artikel "7:50c" 6, artikel "7:50c" 7, artikel "7:50c" 8]
def Deeltijdakte.voldoet (a : Deeltijdakte) : Bool :=
  a.schriftelijkOpDuurzameDrager && a.ondertekend && a.taal.voldoet && a.identiteitEnVerblijfplaats && a.datumEnPlaats && a.ontbindingsformulier && a.gewezenOpOntbinding && a.afzonderlijkOndertekend && a.terHandGesteld

/-- Art. 7:50c lid 1 met art. 3:39: een overeenkomst zonder geschrift of handtekening is nietig, want de wet geeft geen ander gevolg. Aan de andere eisen verbindt zij geen nietigheid. -/
@[artikel "7:50c" 1]
def Deeltijdakte.geldigheid (a : Deeltijdakte) : Geldigheid :=
  ({ zijdigheid := .meerzijdig, gebreken := if a.schriftelijkOpDuurzameDrager && a.ondertekend then [] else [.vorm none] } : Rechtshandeling).geldigheid

/-- **Een mondelinge timeshare bestaat niet; een getekende zonder ontbindingsformulier wel, maar daar kan de consument een jaar langer van af.** Een prijsverhoging die pas bij het tekenen opduikt, geldt niet. -/
theorem art7_50c_akte (o m : Bool) : ({ schriftelijkOpDuurzameDrager := false } : Deeltijdakte).geldigheid = .nietig ∧ ({ ondertekend := false } : Deeltijdakte).geldigheid = .nietig ∧ ({ ontbindingsformulier := false } : Deeltijdakte).geldigheid = .geldig ∧
    ({ ontbindingsformulier := false } : Deeltijdakte).voldoet = false ∧ ({} : Deeltijdakte).voldoet = true ∧ ({ gewezenOpOntbinding := false } : Deeltijdakte).voldoet = false ∧ ({ afzonderlijkOndertekend := false } : Deeltijdakte).voldoet = false ∧
    ({ terHandGesteld := false } : Deeltijdakte).voldoet = false ∧ ({ identiteitEnVerblijfplaats := false } : Deeltijdakte).voldoet = false ∧ ({ datumEnPlaats := false } : Deeltijdakte).voldoet = false ∧ ({ taal := {} } : Deeltijdakte).voldoet = false ∧
    ({ uitdrukkelijkOvereengekomen := o, overmachtHandelaar := m, voorafMeegedeeld := false } : Deeltijdwijziging).geldt = false ∧ ({ uitdrukkelijkOvereengekomen := o, overmachtHandelaar := m, vermeld := false } : Deeltijdwijziging).geldt = false ∧
    ({ uitdrukkelijkOvereengekomen := o, overmachtHandelaar := m } : Deeltijdwijziging).geldt = (o || m) := by cases o <;> cases m <;> decide

/-! ## Veertien dagen bedenktijd (art. 7:50d) -/

/-- De feiten die de bedenktijd bepalen. -/
@[artikel "7:50d" 1, artikel "7:50d" 2, artikel "7:50d" 3]
structure Deeltijdbedenktijd where
  /-- Lid 1 onder a: de dag van de sluiting, ook van een voorovereenkomst. -/
  gesloten : Dag
  /-- Lid 1 onder b: de dag waarop de consument een afschrift ontving. -/
  afschriftOntvangen : Dag
  /-- Lid 2: de dag waarop de informatie van art. 7:50b lid 1 volledig was; `none` zolang zij ontbreekt. -/
  informatieVolledig : Option Dag
  /-- Lid 3: de dag waarop het ingevulde ontbindingsformulier er was; `none` zolang het ontbreekt. -/
  formulierVerstrekt : Option Dag
  deriving DecidableEq, Repr

namespace Deeltijdbedenktijd

/-- Art. 7:50d lid 1: de dag waarna de veertien dagen lopen: het sluiten, of de latere ontvangst van het afschrift. -/
@[artikel "7:50d" 1]
def beginpunt (b : Deeltijdbedenktijd) : Dag := max b.gesloten b.afschriftOntvangen

/-- Art. 7:50d lid 2 en 3: het beginpunt schuift op tot het ontbrekende er is, maar hoogstens tot `uiterst`. -/
@[artikel "7:50d" 2, artikel "7:50d" 3]
def verschoven (van uiterst : Dag) (aangevuld : Option Dag) : Dag := max van (aangevuld.elim uiterst (min uiterst))

/-- Art. 7:50d lid 1–3: de laatste dag van de bedenktijd. Ontbrak informatie, dan komt er hoogstens drie maanden bij; ontbrak het formulier, hoogstens een jaar. Leeskeuze: ontbraken beide, dan telt de langste verlenging en niet de som.
Art. 7:50h onder b 2°: is een uitwisselingsovereenkomst samen met en op hetzelfde tijdstip als een timeshare aangeboden, dan geldt "voor beide overeenkomsten" één termijn, berekend volgens lid 1. `samen`: de bedenktijd van die timeshare, ook als het om de timeshare zelf gaat.
Leeskeuze: het beginpunt van de timeshare telt, zonder de verlengingen van lid 2 en 3, want onder b 2° noemt alleen lid 1. Andere lezing: lid 2 en 3 verlengen "de in lid 1 bedoelde termijn", en art. 7:50h verklaart heel art. 7:50d van toepassing, dus ook de enkele termijn wordt langer als informatie of formulier ontbreekt. -/
@[artikel "7:50d" 1, artikel "7:50d" 2, artikel "7:50d" 3, artikel "7:50h", artikel "7:50i" 1]
def laatsteDag (b : Deeltijdbedenktijd) (verschuif : Dag → Dag := id) (samen : Option Deeltijdbedenktijd := none) : Dag :=
  verschuif (samen.elim (max (verschoven b.beginpunt (maandenLater b.beginpunt 3) b.informatieVolledig) (verschoven b.beginpunt (jarenLater b.beginpunt 1) b.formulierVerstrekt)) (·.beginpunt) + 14)

/-- Art. 7:50d lid 4: is op tijd ontbonden? De verklaring is schriftelijk, op een duurzame gegevensdrager; het verzenden telt, niet de ontvangst. `samen`: zie `laatsteDag`. -/
@[artikel "7:50d" 4]
def ontbonden (b : Deeltijdbedenktijd) (verzonden : Dag) (schriftelijkOpDuurzameDrager : Bool) (verschuif : Dag → Dag := id) (samen : Option Deeltijdbedenktijd := none) : Bool :=
  schriftelijkOpDuurzameDrager && decide (b.gesloten ≤ verzonden) && decide (verzonden ≤ b.laatsteDag verschuif samen)

end Deeltijdbedenktijd

/-- **Veertien dagen bedenktijd, ruim drie maanden als de informatie ontbrak, ruim een jaar als het formulier ontbrak.** Gesloten op 2 maart 2026, afschrift op 6 maart. Komt de informatie alsnog op 1 april, dan loopt de tijd tot en met 15 april. -/
theorem art7_50d_termijnen : let c := Datum.nr ⟨2026, 3, 2⟩; let a := Datum.nr ⟨2026, 3, 6⟩; let b (i f : Option Dag) : Deeltijdbedenktijd := ⟨c, a, i, f⟩
    (b (some c) (some c)).laatsteDag = Datum.nr ⟨2026, 3, 20⟩ ∧ (Deeltijdbedenktijd.mk c c (some c) (some c)).laatsteDag = Datum.nr ⟨2026, 3, 16⟩ ∧ (b none (some c)).laatsteDag = Datum.nr ⟨2026, 6, 20⟩ ∧ (b (some (Datum.nr ⟨2026, 4, 1⟩)) (some c)).laatsteDag = Datum.nr ⟨2026, 4, 15⟩ ∧
    (b (some (Datum.nr ⟨2026, 9, 1⟩)) (some c)).laatsteDag = Datum.nr ⟨2026, 6, 20⟩ ∧ (b (some c) none).laatsteDag = Datum.nr ⟨2027, 3, 20⟩ ∧ (b none none).laatsteDag = Datum.nr ⟨2027, 3, 20⟩ ∧ (b none (some (Datum.nr ⟨2026, 3, 10⟩))).laatsteDag = Datum.nr ⟨2026, 6, 20⟩ ∧
    (b (some c) (some c)).ontbonden (Datum.nr ⟨2026, 3, 20⟩) true = true ∧ (b (some c) (some c)).ontbonden (Datum.nr ⟨2026, 3, 21⟩) true = false ∧ (b none none).ontbonden c false = false ∧ (b none none).ontbonden c true = true ∧ (b none none).ontbonden (c - 1) true = false := by decide +kernel

/-- **Zonder formulier duurt de bedenktijd bij timeshare precies even lang als bij een dienst op afstand waarvan de handelaar het ontbindingsrecht verzweeg** (art. 6:230o lid 2), als het afschrift meteen is gegeven. -/
theorem art7_50d_alsArt6_230o (d : Dag) (i : Option Dag) (hi : i.all (· ≤ d) = true) (h3 : d ≤ jarenLater d 1) :
    (Bedenktijd.mk .dienst d none none).laatsteDag = some ((Deeltijdbedenktijd.mk d d (i.or (some d)) none).laatsteDag) := by
  have hj : maandenLater d 12 = jarenLater d 1 := rfl
  have hv : Deeltijdbedenktijd.verschoven d (maandenLater d 3) (i.or (some d)) ≤ d := by
    cases i with
    | none => simp [Deeltijdbedenktijd.verschoven, Nat.min_le_right]
    | some e => simp only [Option.all_some, decide_eq_true_eq] at hi; exact Nat.max_le.2 ⟨Nat.le_refl _, Nat.le_trans (Nat.min_le_right _ _) hi⟩
  have hw : Deeltijdbedenktijd.verschoven d (jarenLater d 1) none = jarenLater d 1 := Nat.max_eq_right h3
  simp only [Bedenktijd.laatsteDag, Bedenktijd.beginpunt, Option.map_some, Option.elim_none, hj, Deeltijdbedenktijd.laatsteDag, Deeltijdbedenktijd.beginpunt, Nat.max_self, hw, id]
  rw [Nat.max_eq_right h3, Nat.max_eq_right (Nat.le_trans hv h3)]

/-! ## Gevolgen van de ontbinding en het verbod van vooruitbetaling (art. 7:50e en 7:50f) -/

/-- Een overeenkomst die aan de ontbonden overeenkomst vastzit (art. 7:50a onder g en 7:50e lid 2). -/
@[artikel "7:50a", artikel "7:50e" 2]
inductive GekoppeldeOvereenkomst where
  /-- Onder a: een gekoppelde uitwisselingsovereenkomst. -/
  | uitwisseling
  /-- Onder b: een andere aanvullende overeenkomst: diensten bij een timeshare of vakantieproduct, van de handelaar of van een derde volgens afspraak met hem. -/
  | aanvullend (vanHandelaar derdeMetAfspraak : Bool)
  /-- Onder c: een krediet voor de prijs of een deel ervan, van de handelaar of van een derde volgens een regeling met hem. -/
  | krediet (voorDePrijs vanHandelaar derdeMetRegeling : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:50e lid 2 (en 7:50h): vervalt deze overeenkomst van rechtswege en kosteloos mee? -/
@[artikel "7:50e" 2, artikel "7:50h"]
def GekoppeldeOvereenkomst.meeOntbonden (g : GekoppeldeOvereenkomst) (s : Deeltijdsoort) : Bool := match g with
  | .uitwisseling => s.regelGeldt ⟨'e', 2, some 'a'⟩
  | .aanvullend h d => s.regelGeldt ⟨'e', 2, some 'b'⟩ && art6_230q_meeOntbonden true true h d
  | .krediet p h d => s.regelGeldt ⟨'e', 2, some 'c'⟩ && p && (h || d)

/-- Art. 7:50e lid 1: wat de consument na de ontbinding moet betalen voor kosten en voor diensten die al zijn geleverd: niets. -/
@[artikel "7:50e" 1]
def art7_50e_verschuldigd (ontbonden : Bool) (kostenEnDiensten : Nat) : Nat := if ontbonden then 0 else kostenEnDiensten

/-- **Met de timeshare vallen ook het ruilsysteem, het onderhoudscontract en de lening weg.** Stopt alleen het ruilsysteem, dan vervalt alleen de lening daarvoor. Een lening bij de eigen bank blijft altijd. -/
theorem art7_50e_lening (s : Deeltijdsoort) (h d : Bool) (k : Nat) : GekoppeldeOvereenkomst.uitwisseling.meeOntbonden .gebruikInDeeltijd = true ∧ (GekoppeldeOvereenkomst.aanvullend false true).meeOntbonden .gebruikInDeeltijd = true ∧
    (GekoppeldeOvereenkomst.aanvullend false false).meeOntbonden s = false ∧ (GekoppeldeOvereenkomst.krediet true h d).meeOntbonden s = (h || d) ∧ (GekoppeldeOvereenkomst.krediet false h d).meeOntbonden s = false ∧ GekoppeldeOvereenkomst.uitwisseling.meeOntbonden .uitwisseling = false ∧
    (GekoppeldeOvereenkomst.aanvullend h d).meeOntbonden .bijstandBijVerhandelen = false ∧ GekoppeldeOvereenkomst.uitwisseling.meeOntbonden .vakantieproduct = true ∧ art7_50e_verschuldigd true k = 0 ∧ art7_50e_verschuldigd false k = k := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩ <;> cases s <;> cases h <;> cases d <;> rfl

/-- Wat een handelaar tijdens de bedenktijd niet mag vragen (art. 7:50f lid 1). -/
@[artikel "7:50f" 1]
inductive Voorschotvorm where
  /-- a -/ | vooruitbetaling
  /-- b -/ | garantie
  /-- c -/ | reservering
  /-- d -/ | schuldbekentenis
  /-- e -/ | andereVergoeding
  deriving DecidableEq, Repr

/-- Art. 7:50f lid 1 en 7:50h onder a 2°: de laatste dag van het verbod om iets te vragen: zolang de consument kan ontbinden, dus met dezelfde `verschuif` (art. 7:50i lid 1) en dezelfde enkele termijn (`samen`, art. 7:50h onder b 2°) als `Deeltijdbedenktijd.laatsteDag`.
Bij bijstand duurt het tot de overdracht, de overname of een ander einde (`afgerond`); `none`: het verbod loopt nog. De enkele termijn bestaat alleen voor een timeshare en een uitwisselingsovereenkomst. -/
@[artikel "7:50f" 1, artikel "7:50h", artikel "7:50i" 1]
def Deeltijdsoort.verbodTot (s : Deeltijdsoort) (b : Deeltijdbedenktijd) (afgerond : Option Dag) (verschuif : Dag → Dag := id) (samen : Option Deeltijdbedenktijd := none) : Option Dag :=
  if s == .bijstandBijVerhandelen then afgerond else some (b.laatsteDag verschuif (if s == .vakantieproduct then none else samen))

/-- Art. 7:50f lid 1: mag de handelaar op dag `d` hierom vragen? Geen enkele vorm mag zolang het verbod loopt. -/
@[artikel "7:50f" 1, artikel "7:50h"]
def Voorschotvorm.toegestaan (_ : Voorschotvorm) (s : Deeltijdsoort) (b : Deeltijdbedenktijd) (afgerond : Option Dag) (d : Dag) (verschuif : Dag → Dag := id) (samen : Option Deeltijdbedenktijd := none) : Bool :=
  (s.verbodTot b afgerond verschuif samen).any (· < d)

/-- Art. 7:50f lid 2: wat binnen de termijn van lid 1 is vooruitbetaald, geldt als onverschuldigd betaald. -/
@[artikel "7:50f" 2]
def art7_50f_terug (bedrag : Nat) (s : Deeltijdsoort) (b : Deeltijdbedenktijd) (afgerond : Option Dag) (d : Dag) (verschuif : Dag → Dag := id) (samen : Option Deeltijdbedenktijd := none) : Option PrestatieZonderRechtsgrond :=
  art6_203_terugvordering (Voorschotvorm.vooruitbetaling.toegestaan s b afgerond d verschuif samen) (.geldsom bedrag)

/-- **Een aanbetaling op dag drie krijgt de consument terug, en wie belooft een timeshare te verkopen, mag pas geld vragen als die is verkocht.** Ook een handtekening onder een schuldbekentenis mag niet. -/
theorem art7_50f_aanbetaling (d : Dag) (v : Voorschotvorm) : let b : Deeltijdbedenktijd := ⟨100, 100, some 100, some 100⟩
    art7_50f_terug 50000 .gebruikInDeeltijd b none 103 = some (.geldsom 50000) ∧ art7_50f_terug 50000 .gebruikInDeeltijd b none 114 = some (.geldsom 50000) ∧ art7_50f_terug 50000 .gebruikInDeeltijd b none 115 = none ∧ v.toegestaan .bijstandBijVerhandelen b none d = false ∧
    v.toegestaan .bijstandBijVerhandelen b (some 200) 200 = false ∧ v.toegestaan .bijstandBijVerhandelen b (some 200) 201 = true ∧ Voorschotvorm.schuldbekentenis.toegestaan .uitwisseling b (some 1) 114 = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel⟩

/-- **Zolang de consument kan ontbinden, mag de handelaar niets vragen**, ook niet als de bedenktijd door een weekend langer duurt of voor twee overeenkomsten samen geldt. Bij bijstand bij verhandelen is dat anders: daar eindigt het verbod met de overdracht of overname, en die kan er zijn terwijl de consument nog kan ontbinden (art. 7:50h onder a 2°, `art7_50h_bijstandEerder`). -/
theorem art7_50f_zolangBedenktijd (v : Voorschotvorm) (s : Deeltijdsoort) (b : Deeltijdbedenktijd) (e : Option Dag) (d : Dag) (f : Dag → Dag) (samen : Option Deeltijdbedenktijd) (hs : s = .gebruikInDeeltijd ∨ s = .uitwisseling ∨ (s = .vakantieproduct ∧ samen = none))
    (h : b.ontbonden d true f samen = true) : v.toegestaan s b e d f samen = false := by
  have hd : ¬ b.laatsteDag f samen < d := by
    simp only [Deeltijdbedenktijd.ontbonden, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Nat.not_lt.2 h.2
  rcases hs with rfl | rfl | ⟨rfl, rfl⟩ <;> simpa [Voorschotvorm.toegestaan, Deeltijdsoort.verbodTot] using hd

/-- **Is de timeshare binnen vijf dagen verkocht, dan mag de bemiddelaar daarna zijn geld vragen, ook al loopt de bedenktijd nog.** Bij een timeshare zelf maakt zo'n einde niets uit. -/
theorem art7_50h_bijstandEerder : let b : Deeltijdbedenktijd := ⟨100, 100, some 100, some 100⟩
    b.ontbonden 106 true = true ∧ Voorschotvorm.vooruitbetaling.toegestaan .bijstandBijVerhandelen b (some 105) 106 = true ∧ Voorschotvorm.vooruitbetaling.toegestaan .bijstandBijVerhandelen b (some 105) 105 = false ∧ Voorschotvorm.vooruitbetaling.toegestaan .gebruikInDeeltijd b (some 105) 106 = false := by decide +kernel

/-- **Loopt de bedenktijd door tot maandag, dan ook het verbod om geld te vragen.** Gesloten op zaterdag 7 maart 2026: de veertien dagen eindigen op zaterdag 21 maart. Wijst de verordening van art. 7:50i lid 1 maandag 23 maart aan, dan is een aanbetaling van zondag 22 maart onverschuldigd en een van dinsdag niet. -/
theorem art7_50f_weekend : let z := Datum.nr ⟨2026, 3, 7⟩; let b : Deeltijdbedenktijd := ⟨z, z, some z, some z⟩; let f (d : Dag) : Dag := if d = Datum.nr ⟨2026, 3, 21⟩ then d + 2 else d; let zondag := Datum.nr ⟨2026, 3, 22⟩
    b.ontbonden zondag true f = true ∧ Voorschotvorm.garantie.toegestaan .gebruikInDeeltijd b none zondag f = false ∧ art7_50f_terug 50000 .gebruikInDeeltijd b none zondag f = some (.geldsom 50000) ∧ art7_50f_terug 50000 .gebruikInDeeltijd b none (zondag + 1) f = some (.geldsom 50000) ∧
    art7_50f_terug 50000 .gebruikInDeeltijd b none (zondag + 2) f = none ∧ art7_50f_terug 50000 .gebruikInDeeltijd b none zondag = none := by decide +kernel

/-! ## Vakantieproducten, ruil samen met timeshare en slot (art. 7:50g, 7:50h en 7:50i) -/

/-- Art. 7:50g lid 2: is dit betaalschema (per jaar één bedrag, met de ledencontributie erin) toegestaan? Alleen gelijke jaarlijkse termijnen. -/
@[artikel "7:50g" 2]
def art7_50g_gelijkeTermijnen (perJaar : List Nat) : Bool := perJaar.all fun t => perJaar.all (· == t)

/-- Art. 7:50g lid 2: de gelijke jaarlijkse termijn: "de prijs … met inbegrip van de eventuele ledencontributie", gedeeld door het aantal jaren. Leeskeuze: naar boven afgerond op een cent, zodat de prijs helemaal wordt betaald; de termijnen zijn samen dan soms een paar cent meer dan de prijs. Andere lezing: naar beneden, want meer dan de prijs is hij niet schuldig. Wat partijen over de verdeling afspraken, telt niet. -/
@[artikel "7:50g" 2]
def art7_50g_termijn (prijs jaren : Nat) : Nat := (prijs + jaren - 1) / jaren

/-- Art. 7:50g lid 2: wat in een jaar boven de gelijke termijn is betaald, is onverschuldigd. Leeskeuze: van een te hoge betaling alleen het meerdere, want de gelijke termijn zelf was hij schuldig. Andere lezing: "elke andere betaling" is de hele betaling die van de gelijke termijn afwijkt, en die komt dan helemaal terug. -/
@[artikel "7:50g" 2]
def art7_50g_onverschuldigd (prijs jaren betaald : Nat) : Option PrestatieZonderRechtsgrond := teVeelBetaald betaald (art7_50g_termijn prijs jaren)

/-- Art. 7:50g lid 3: kwam het betalingsverzoek op tijd en goed: schriftelijk, op een duurzame gegevensdrager en minstens veertien dagen voor de vervaldag? -/
@[artikel "7:50g" 3]
def art7_50g_verzoek (verzonden vervaldag : Dag) (schriftelijkOpDuurzameDrager : Bool) : Bool := schriftelijkOpDuurzameDrager && decide (verzonden + 14 ≤ vervaldag)

/-- Art. 7:50g lid 4: kan de consument zonder boete opzeggen? Vanaf de tweede termijn, binnen veertien dagen na de ontvangst van het betalingsverzoek. -/
@[artikel "7:50g" 4, artikel "7:50i" 1]
def art7_50g_opzeggen (termijnnummer : Nat) (verzoekOntvangen opgezegd : Dag) (verschuif : Dag → Dag := id) : Bool := decide (2 ≤ termijnnummer) && decide (verzoekOntvangen ≤ opgezegd) && decide (opgezegd ≤ verschuif (verzoekOntvangen + 14))

/-- **Een vakantieclub kan niet het eerste jaar alles innen, en elk jaar kan het lid eruit als de rekening komt.** Bij de eerste rekening nog niet: dan is er de bedenktijd. -/
theorem art7_50g_vakantieclub (r : Dag) : art7_50g_gelijkeTermijnen [90000, 10000, 10000] = false ∧ art7_50g_gelijkeTermijnen [30000, 30000, 30000] = true ∧ art7_50g_onverschuldigd 90000 3 90000 = some (.geldsom 60000) ∧ art7_50g_onverschuldigd 90000 3 30000 = none ∧
    art7_50g_opzeggen 1 r r = false ∧ art7_50g_opzeggen 2 r r = true ∧ art7_50g_opzeggen 2 r (r + 14) = true ∧ art7_50g_opzeggen 2 r (r + 15) = false ∧ art7_50g_verzoek r (r + 14) true = true ∧ art7_50g_verzoek r (r + 13) true = false ∧ art7_50g_verzoek r (r + 14) false = false := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [art7_50g_opzeggen, art7_50g_verzoek]

/-- **Eerst € 900 en dan twee keer € 100 is geen gelijke verdeling: van de eerste betaling is € 533,33 onverschuldigd.** De termijn volgt uit de prijs van € 1.100 en de drie jaar, niet uit het schema van de club. Blijft er bij het delen één cent over, zoals bij € 1.000 over drie jaar, dan gaat de termijn een cent omhoog. -/
theorem art7_50g_scheefSchema : let schema := [90000, 10000, 10000]
    art7_50g_termijn schema.sum schema.length = 36667 ∧ schema.map (art7_50g_onverschuldigd schema.sum schema.length) = [some (.geldsom 53333), none, none] ∧ art7_50g_termijn 90000 3 = 30000 ∧ art7_50g_termijn 100000 3 = 33334 := by decide

/-- **De enkele termijn kan de ruilklant tijd kosten.** Ontbrak bij het ruilsysteem het formulier, dan heeft hij los een jaar langer, maar samen met een timeshare naar de letter maar veertien dagen. Dezelfde dag geldt dan voor de timeshare, ook als daar het formulier ontbrak. -/
theorem art7_50h_enkeleTermijn : let u : Deeltijdbedenktijd := ⟨100, 100, some 100, none⟩; let t : Deeltijdbedenktijd := ⟨100, 102, some 100, none⟩
    u.laatsteDag = 479 ∧ u.laatsteDag id (some t) = 116 ∧ t.laatsteDag id (some t) = 116 ∧ u.ontbonden 116 true id (some t) = true ∧ u.ontbonden 117 true id (some t) = false ∧ u.ontbonden 117 true = true := by decide +kernel

/-- **Het verbod om geld te vragen eindigt met die enkele termijn**: na dag 116 mag de ruilorganisatie vragen, zonder timeshare ernaast pas na dag 479. Een vakantieproduct kent geen enkele termijn. -/
theorem art7_50h_enkelVerbod : let u : Deeltijdbedenktijd := ⟨100, 100, some 100, none⟩; let t : Deeltijdbedenktijd := ⟨100, 102, some 100, none⟩; let mag (s : Deeltijdsoort) (d : Dag) (samen : Option Deeltijdbedenktijd) := Voorschotvorm.vooruitbetaling.toegestaan s u none d id samen
    mag .uitwisseling 116 (some t) = false ∧ mag .uitwisseling 117 (some t) = true ∧ mag .gebruikInDeeltijd 117 (some t) = true ∧ mag .uitwisseling 117 none = false ∧ mag .uitwisseling 480 none = true ∧ mag .vakantieproduct 117 (some t) = false ∧
    art7_50f_terug 50000 .uitwisseling u none 117 id (some t) = none ∧ art7_50f_terug 50000 .uitwisseling u none 116 id (some t) = some (.geldsom 50000) := by decide +kernel

/-- Art. 7:50i lid 2: het gevolg van een beding dat ten nadele van de consument van de titel afwijkt. -/
@[artikel "7:50i" 2]
def art7_50i_beding (tenNadeleConsument : Bool) : Geldigheid := halfdwingend tenNadeleConsument false

/-- Waar de overeenkomst over gaat, als het recht van een land buiten de Unie en de EER is gekozen (art. 7:50i lid 3). -/
@[artikel "7:50i" 3]
inductive Deeltijdaanknoping where
  /-- Onder a: een onroerende zaak. -/
  | onroerend (inUnieOfEER : Bool)
  /-- Onder b: niet rechtstreeks een onroerende zaak. De handelaar is actief in een lidstaat of EER-staat, of richt zich daarop, en de overeenkomst valt onder die activiteit. -/
  | anders (actiefInUnieOfEER gerichtOpUnieOfEER valtOnderActiviteit : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:50i lid 3: past de rechter de beschermende bepalingen toe, ook al geldt het recht van een derde land? -/
@[artikel "7:50i" 3]
def Deeltijdaanknoping.beschermd : Deeltijdaanknoping → Bool
  | .onroerend b => b
  | .anders a g v => (a || g) && v

/-- **Een Turks appartement met Turks recht valt buiten de titel, een Spaans niet, en een vakantieclub uit Dubai die hier belt evenmin.** Een beding dat de bedenktijd uitsluit, is vernietigbaar; een langere bedenktijd is geldig. -/
theorem art7_50i_derdeLand (a g : Bool) : (Deeltijdaanknoping.onroerend false).beschermd = false ∧ (Deeltijdaanknoping.onroerend true).beschermd = true ∧ (Deeltijdaanknoping.anders false true true).beschermd = true ∧ (Deeltijdaanknoping.anders true false true).beschermd = true ∧
    (Deeltijdaanknoping.anders false false true).beschermd = false ∧ (Deeltijdaanknoping.anders a g false).beschermd = false ∧ art7_50i_beding true = .vernietigbaar ∧ art7_50i_beding false = .geldig := by cases a <;> cases g <;> decide

end Wetgeving.BurgerlijkWetboek
