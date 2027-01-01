import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Herstructurering

/-!
# Burgerlijk Wetboek Boek 2, titel 7 afdeling 2: fusie, wie, wat en gevolgen (art. 2:309–2:313 en 2:319–2:321)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Wat fusie met splitsing deelt, staat in `Herstructurering.lean` en `HerstructureringBesluit.lean`: daar staan ook art. 2:308, 2:312 lid 3 en 4 (ondertekening), 2:313
lid 2 en 5 (verse cijfers), 2:321 lid 3 en 4 en 2:322. Stukken, verzet, besluit, akte en vernietiging (art. 2:314–2:318 en 2:323) staan in `Fusiebesluit.lean`.
Art. 2:313a, 2:317a, 2:323a en 2:323b zijn vervallen.

Art. 2:311 lid 2 en 2:313 lid 3 verwijzen naar art. 2:325 lid 4, 2:330a, 2:333, 2:333a (afdeling 3) en 2:333h lid 2 (afdeling 3A). Of een aandeel volgens art. 2:325 lid 4 vervalt, volgt hier uit wie de houder is; de
uitkomst van de andere komt op één plek binnen: `FusieBijzondereUitkomst`.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:312 lid 2 onder c, d en i: is er niemand met een bijzonder recht, niemand met een voordeel of geen goedkeuring nodig, dan hoeft het voorstel daarover
  niets te zeggen. Andere lezing: het voorstel vermeldt dan dat er niets is.
- Art. 2:312 lid 2 onder g: maatregelen over lidmaatschap of aandeelhouderschap zijn alleen te vermelden als er door de fusie iets van overgaat, dus niet als er alleen stichtingen
  verdwijnen, als de verkrijger alle aandelen of het enige lidmaatschap al heeft (art. 2:310 lid 4 en 2:333 lid 1), als alle aandelen van of voor fuserende vennootschappen zijn en vervallen (art. 2:325 lid 4), of als alles van één persoon is en er geen aandelen bij komen
  (art. 2:333 lid 2).
  Andere lezing: het voorstel zegt dan dat er niets overgaat.
- Art. 2:312 lid 4: "Tenzij alle fuserende rechtspersonen verenigingen of stichtingen zijn" geldt ook voor de tweede zin ("Voorts vermeldt het voorstel …"), over goodwill en uitkeerbare reserves.
  "Voorts" bouwt voort op de eerste zin. Andere lezing: de uitzondering staat alleen in de eerste zin, en ook een fusie van twee verenigingen vermeldt ze.
- Art. 2:313 lid 4: bij een stichting die met haar eigen bv fuseert, zijn "de leden of aandeelhouders van de fuserende rechtspersonen" alleen die van de bv. Stemt die enige aandeelhouder, de
  stichting zelf, in, dan vervalt naar de letter ook de toelichting van de stichting. Andere lezing: lid 4 gaat alleen over partijen met leden of aandeelhouders, en de stichting moet haar toelichting geven.
- Art. 2:313 lid 4 en 2:315 lid 3: alle leden of aandeelhouders van alle fuserende rechtspersonen stemmen in. Zijn er geen, zoals bij twee stichtingen, dan kan
  niemand instemmen en blijft de plicht bestaan. Andere lezing: dan stemt niemand tegen en vervalt de plicht.
- Art. 2:321 lid 1: gaat de verantwoording in op 1 januari, dan eindigt het laatste boekjaar op 31 december.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat een fusie is (art. 2:309) -/

/-- Een gewone organisatie met statuten in een notariële akte. -/
def fusieOrganisatie : Organisatie := { heeftLeden := true, meerzijdigOpgericht := true, notarieleAkte := true, statuten := some { naam := none, zetel := none, doel := none } }

/-- Een fuserende rechtspersoon. Rechtspersonen en personen zijn nummers. -/
@[artikel "2:309", artikel "2:310" 4]
structure Fusiepartij where
  nummer : Nat
  vorm : Rechtsvorm
  /-- Bij een vereniging: haar statuten en akte (art. 2:308 lid 2). -/
  organisatie : Organisatie
  vanAppartementseigenaars : Bool
  toestand : Titel7Toestand
  /-- De leden of aandeelhouders, ieder één keer. Leeg: zij zijn niet bekend, of het is een stichting. -/
  houders : List Nat
  /-- Wie "anders dan als lid of aandeelhouder" een bijzonder recht tegenover deze partij heeft (art. 2:312 lid 2 onder c, 2:313 lid 3 en 2:320 lid 1). Het voorstel en de toelichting halen het allebei hier. -/
  bijzonderGerechtigden : List Nat
  deriving DecidableEq, Repr

/-- Een partij voor voorbeelden: met een notariële akte, niet ontbonden of insolvent, en zonder houders van bijzondere rechten. Een echte `Fusiepartij` heeft geen standaardwaarden: wie iets niet weet, kan het niet stil overslaan. -/
def fusiePartij (nummer : Nat) (vorm : Rechtsvorm) (houders : List Nat) : Fusiepartij :=
  { nummer, vorm, organisatie := fusieOrganisatie, vanAppartementseigenaars := false, toestand := {}, houders, bijzonderGerechtigden := [] }

/-- Wie het vermogen verkrijgt. -/
@[artikel "2:309"]
inductive Fusieverkrijger where
  /-- "een van deze": een van de fuserende rechtspersonen. -/
  | partij (nummer : Nat)
  /-- "een nieuwe rechtspersoon die bij deze rechtshandeling door hen samen wordt opgericht". -/
  | nieuw (nummer : Nat) (vorm : Rechtsvorm)
  deriving DecidableEq, Repr

/-- Het nummer van de verkrijgende rechtspersoon (art. 2:309). -/
def Fusieverkrijger.nummer : Fusieverkrijger → Nat
  | .partij n | .nieuw n _ => n

/-- Een (voorgenomen) fusie. -/
@[artikel "2:309"]
structure Fusie where
  partijen : List Fusiepartij
  verkrijger : Fusieverkrijger
  deriving DecidableEq, Repr

/-- Art. 2:309: een rechtshandeling "van twee of meer rechtspersonen", waarbij een van hen of een nieuwe rechtspersoon verkrijgt. -/
@[artikel "2:309"]
def art2_309_isFusie (f : Fusie) : Bool :=
  let nummers := f.partijen.map (·.nummer)
  decide (2 ≤ nummers.length) && decide nummers.Nodup && match f.verkrijger with
    | .partij n => nummers.contains n
    | .nieuw n _ => !nummers.contains n

/-- Art. 2:309: het vermogen van rechtspersoon `n` na de fusie: de verkrijger heeft alles wat de partijen hadden, "onder algemene titel", dus ook de schulden. Wie
verdwijnt, houdt niets over. `vermogen`: wat ieder ervoor had. -/
@[artikel "2:309", artikel "2:311" 1]
def Fusie.vermogenNa (f : Fusie) (vermogen : Nat → List String) (n : Nat) : List String :=
  if n == f.verkrijger.nummer then f.partijen.flatMap (vermogen ·.nummer) else if f.partijen.any (·.nummer == n) then [] else vermogen n

/-- Art. 2:311 lid 1: wie door de fusie ophoudt te bestaan: alle fuserende rechtspersonen "Met uitzondering van de verkrijgende". -/
@[artikel "2:311" 1]
def Fusie.verdwijnend (f : Fusie) : List Fusiepartij := f.partijen.filter (·.nummer != f.verkrijger.nummer)

/-- Twee bv's: 1 neemt 2 over. De aandelen in 2 zijn van persoon 9. -/
def fusieVoorbeeld : Fusie := { partijen := [fusiePartij 1 .beslotenVennootschap [8], fusiePartij 2 .beslotenVennootschap [9]], verkrijger := .partij 1 }

/-- **Neemt de ene bv de andere over, dan krijgt zij ook haar schulden, en de andere bestaat niet meer.** Richten zij samen een nieuwe op, dan verdwijnen zij
allebei. Alleen kun je niet fuseren, en wie niet meedoet, kan niet verkrijgen. -/
theorem art2_309_311_overgang : let f := fusieVoorbeeld; let g : Fusie := { f with verkrijger := .nieuw 3 .naamlozeVennootschap }
    let v (n : Nat) := if n = 1 then ["pand"] else if n = 2 then ["voorraad", "schuld"] else if n = 4 then ["auto"] else []
    art2_309_isFusie f = true ∧ art2_309_isFusie g = true ∧ art2_309_isFusie { f with partijen := f.partijen.take 1 } = false ∧ art2_309_isFusie { f with verkrijger := .partij 7 } = false ∧
    art2_309_isFusie { f with verkrijger := .nieuw 2 .beslotenVennootschap } = false ∧ art2_309_isFusie { f with partijen := f.partijen ++ f.partijen } = false ∧
    f.vermogenNa v 1 = ["pand", "voorraad", "schuld"] ∧ f.vermogenNa v 2 = [] ∧ f.vermogenNa v 4 = ["auto"] ∧ g.vermogenNa v 3 = ["pand", "voorraad", "schuld"] ∧ g.vermogenNa v 1 = [] ∧
    f.verdwijnend.map (·.nummer) = [2] ∧ g.verdwijnend.map (·.nummer) = [1, 2] := by decide

/-- Een naamloze of besloten vennootschap. -/
@[artikel "2:324"]
def titel7NvOfBv (v : Rechtsvorm) : Bool := (Titel7Vennootschap.nederlands v).nvOfBv

/-- Deze partij is een nv of bv. -/
@[artikel "2:324"]
def Fusiepartij.vennootschap (p : Fusiepartij) : Bool := titel7NvOfBv p.vorm

/-- Art. 2:333 lid 1: de verkrijgende vennootschap houdt alle aandelen in deze partij, of is "het enige lid" van deze vereniging, coöperatie of onderlinge waarborgmaatschappij. -/
@[artikel "2:333" 1]
def Fusie.eigenDochter (f : Fusie) (p : Fusiepartij) : Bool :=
  f.partijen.any fun v => f.verkrijger == .partij v.nummer && v.vennootschap && p.houders == [v.nummer] &&
    (p.vennootschap || [Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij].contains p.vorm)

/-- Wie de aandelen heeft, op één plek. De houders van de partijen komen altijd uit `Fusiepartij.houders`; `c` zegt daarvan alleen hoeveel zij hebben, voor wiens rekening en of zij ermee kunnen stemmen, en wie
hogerop de aandelen heeft. Zo kunnen de twee elkaar niet tegenspreken. -/
@[artikel "2:333" 2]
def Fusie.alleBezit (f : Fusie) (c : Concern) : List Belang :=
  (f.partijen.flatMap fun p => p.houders.flatMap fun h =>
    let regels := c.belangen.filter fun a => a.van == p.nummer && a.houder == h
    if regels.isEmpty then [{ houder := h, van := p.nummer, lidOfAandeelhouder := true }] else regels) ++ c.belangen.filter fun a => !f.partijen.any (·.nummer == a.van)

/-! ## Wie met wie mag fuseren (art. 2:310) -/

/-- Art. 2:310 lid 4: een verkrijgende vereniging, coöperatie, onderlinge of stichting kan ook fuseren met een nv of bv "waarvan zij alle aandelen houdt"; een
verkrijgende stichting, nv of bv ook met een vereniging, coöperatie of onderlinge "waarvan zij het enige lid is". -/
@[artikel "2:310" 4]
def art2_310_lid4 (verkrijger verdwijnend : Fusiepartij) : Bool :=
  let vennootschap := [Rechtsvorm.naamlozeVennootschap, .beslotenVennootschap]
  let metLeden := [Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij]
  verdwijnend.houders == [verkrijger.nummer] &&
    (((.stichting :: metLeden).contains verkrijger.vorm && vennootschap.contains verdwijnend.vorm) || ((.stichting :: vennootschap).contains verkrijger.vorm && metLeden.contains verdwijnend.vorm))

/-- Deze verdwijnende partij valt onder art. 2:310 lid 4. Bij een nieuwe verkrijger kan dat niet: die kan nog geen aandelen of lidmaatschap hebben. -/
@[artikel "2:310" 4]
def Fusie.viaLid4 (f : Fusie) (verdwijnend : Fusiepartij) : Bool := f.partijen.any fun v => f.verkrijger == .partij v.nummer && art2_310_lid4 v verdwijnend

/-- Art. 2:310 lid 1–4: de rechtsvormen passen bij elkaar. -/
@[artikel "2:310" 1, artikel "2:310" 2, artikel "2:310" 3, artikel "2:310" 4]
def art2_310_vormen (f : Fusie) : Bool := match f.verkrijger with
  | .nieuw _ vorm => f.partijen.all (·.vorm.zelfdeInTitel7 vorm)
  | .partij n => f.partijen.any fun v => v.nummer == n && f.verdwijnend.all fun p => p.vorm.zelfdeInTitel7 v.vorm || f.viaLid4 p

/-- Art. 2:308–2:310: deze fusie mag: titel 7 geldt voor elke partij, de vormen passen, en geen partij heeft na ontbinding al uitgekeerd, is failliet of heeft
surseance. -/
@[artikel "2:308" 1, artikel "2:308" 2, artikel "2:310" 5, artikel "2:310" 6]
def Fusie.toegestaan (f : Fusie) : Bool :=
  art2_309_isFusie f && f.partijen.all (fun p => art2_308_geldt p.vorm p.organisatie p.vanAppartementseigenaars && !p.toestand.uitgekeerdNaOntbinding && !p.toestand.insolvent) &&
    art2_310_vormen f

/-- **Een stichting kan haar eigen bv opslokken, maar niet die van een ander, en de bv nooit de stichting.** Een bv kan opgaan in een nv, of samen met een nv in een
nieuwe bv. Een vereniging kan een coöperatie niet overnemen, ook niet als zij het enige lid is; een bv kan dat wel. Dat geldt ook als er meer partijen zijn. -/
theorem art2_310_vormen_gevallen : let f (a b : Rechtsvorm) (houders : List Nat) : Fusie := { partijen := [fusiePartij 1 a [], fusiePartij 2 b houders], verkrijger := .partij 1 }
    let n (a b c : Rechtsvorm) : Fusie := { f a b [1] with verkrijger := .nieuw 3 c }
    (f .beslotenVennootschap .naamlozeVennootschap [9]).toegestaan = true ∧ (f .vereniging .vereniging [7, 8]).toegestaan = true ∧ (f .stichting .stichting []).toegestaan = true ∧
    [Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij, .stichting].all (fun v => (f v .beslotenVennootschap [1]).toegestaan && (f v .naamlozeVennootschap [1]).toegestaan) = true ∧
    [Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij].all (fun v => (f .stichting v [1]).toegestaan && (f .beslotenVennootschap v [1]).toegestaan && (f .naamlozeVennootschap v [1]).toegestaan) = true ∧
    (f .stichting .beslotenVennootschap [1, 9]).toegestaan = false ∧ (f .stichting .beslotenVennootschap []).toegestaan = false ∧ (f .beslotenVennootschap .vereniging [1, 9]).toegestaan = false ∧
    (f .beslotenVennootschap .stichting [1]).toegestaan = false ∧ (f .vereniging .stichting [1]).toegestaan = false ∧ (f .vereniging .cooperatie [1]).toegestaan = false ∧
    (n .beslotenVennootschap .naamlozeVennootschap .beslotenVennootschap).toegestaan = true ∧ (n .vereniging .vereniging .stichting).toegestaan = false ∧
    (n .stichting .beslotenVennootschap .stichting).toegestaan = false ∧
    ({ partijen := [fusiePartij 1 .beslotenVennootschap [], fusiePartij 2 .vereniging [1], fusiePartij 3 .vereniging [9]], verkrijger := .partij 1 } : Fusie).toegestaan = false := by decide

/-- **Is één partij failliet, of ontbonden en al aan het uitkeren, dan gaat de hele fusie niet door**, wie van beiden het ook is. Een club zonder notaris en een
vereniging van eigenaars kunnen ook niet meedoen. -/
theorem art2_310_lid5_6_eenPartij : let f := fusieVoorbeeld
    let met (i : Nat) (t : Titel7Toestand) : Fusie := { f with partijen := f.partijen.map fun p => if p.nummer = i then { p with toestand := t } else p }
    let ver (p : Fusiepartij) : Fusie := { partijen := [fusiePartij 1 .vereniging [], p], verkrijger := .partij 1 }
    f.toegestaan = true ∧ (met 1 { insolventie := .faillissement }).toegestaan = false ∧ (met 2 { insolventie := .surseance }).toegestaan = false ∧ (met 2 { ontbonden := true }).toegestaan = true ∧
    (met 2 { ontbonden := true, uitkeringUitVereffening := true }).toegestaan = false ∧ (ver (fusiePartij 2 .vereniging [])).toegestaan = true ∧
    (ver { fusiePartij 2 .vereniging [] with vanAppartementseigenaars := true }).toegestaan = false ∧
    (ver { fusiePartij 2 .vereniging [] with organisatie := { fusieOrganisatie with notarieleAkte := false } }).toegestaan = false ∧
    { f with verkrijger := .partij 7 }.toegestaan = false := by decide

/-! ## De leden en aandeelhouders (art. 2:311 lid 2) -/

/-- De uitkomst van artikelen uit afdeling 3 en 3A voor de aandelen van één houder in een verdwijnende vennootschap. Dit is de enige plek waar die artikelen hier
binnenkomen. Art. 2:325 lid 4 staat er niet bij: dat volgt uit de houder (`Fusie.vervaltDoor325`). -/
@[artikel "2:311" 2]
structure FusieBijzondereUitkomst where
  /-- Art. 2:330a lid 3: de houder van een winstrecht- of stemrechtloos aandeel vroeg schadeloosstelling, en het aandeel vervalt. -/
  vervaltDoor330a : Bool := false
  /-- Art. 2:333 lid 2: één houder heeft alles en er worden geen aandelen toegekend (`Fusie.inEenHand`, dat met `houders` rekent). Dat de verkrijger alles al heeft (lid 1 en art. 2:310 lid 4), is geen
  invoer: dat volgt uit `houders` (`Fusie.eigenDochter` en `Fusie.viaLid4`). -/
  inEenHand333 : Bool := false
  /-- Art. 2:333a: de akte bepaalt dat hij aandeelhouder wordt van deze groepsmaatschappij. -/
  groepsmaatschappij333a : Option Nat := none
  /-- Art. 2:333h lid 2: hij stemde tegen een fusie over de grens, vroeg schadeloosstelling, en het aandeel vervalt. -/
  vervaltDoor333h : Bool := false
  deriving DecidableEq, Repr

/-- Het belang van één lid of aandeelhouder in een fuserende rechtspersoon. -/
@[artikel "2:311" 2]
structure Fusiebelang where
  /-- De rechtspersoon waarin hij het belang heeft. -/
  inRechtspersoon : Nat
  houder : Nat
  /-- Voor eigen rekening of voor die van een ander (`Aandeelhouding`). -/
  houding : Aandeelhouding := .eigenRekening
  /-- Zijn aandelen, met de ruilverhouding: zoveel nieuwe aandelen voor zoveel oude. `none`: een lidmaatschap. -/
  aandelen : Option (Nat × Nat × Nat) := none
  uitkomst : FusieBijzondereUitkomst := {}
  deriving DecidableEq, Repr

/-- Wat er van een lidmaatschap of aandelen wordt. -/
@[artikel "2:311" 2]
inductive Fusieopvolging where
  /-- Hij had een belang in de verkrijger of in een ander en houdt dat. -/
  | behoudt
  | lidOfAandeelhouderVan (rechtspersoon : Nat)
  | niets
  deriving DecidableEq, Repr

/-- Art. 2:325 lid 4: dit aandeel in een verdwijnende vennootschap vervalt: het wordt "gehouden door of voor rekening van de fuserende vennootschappen" (`fuserend`). -/
@[artikel "2:325" 4]
def titel7AandeelVervalt (fuserend : List Nat) (houder : Nat) (houding : Aandeelhouding) : Bool := fuserend.contains houder || fuserend.contains (houding.kapitaalBij houder)

/-- Art. 2:325 lid 4: dit belang vervalt: het zijn aandelen in een fuserende nv of bv, gehouden door of voor rekening van een van de fuserende vennootschappen, ook als die zelf verdwijnt. Een groepsmaatschappij die de
aandelen toekent, telt mee (art. 2:333a lid 3). Een lidmaatschap is geen aandeel. Neemt een stichting of vereniging haar eigen nv of bv over, dan geldt dit lid niet (art. 2:333 lid 3), maar dat maakt niets uit: dan komt er volgens
art. 2:310 lid 4 ook niets in de plaats. -/
@[artikel "2:311" 2, artikel "2:325" 4]
def Fusie.vervaltDoor325 (f : Fusie) (b : Fusiebelang) : Bool :=
  let vennootschappen := (f.partijen.filter (·.vennootschap)).map (·.nummer)
  vennootschappen.contains b.inRechtspersoon && titel7AandeelVervalt (vennootschappen ++ b.uitkomst.groepsmaatschappij333a.toList) b.houder b.houding

/-- Art. 2:311 lid 2: leden of aandeelhouders van de verdwijnende rechtspersonen "worden door de fusie lid of aandeelhouder van de verkrijgende", behalve in de gevallen
van art. 2:310 lid 4 en van afdeling 3 en 3A, "of wanneer krachtens de ruilverhouding … zelfs geen recht bestaat op een enkel aandeel". -/
@[artikel "2:311" 2]
def Fusie.opvolging (f : Fusie) (b : Fusiebelang) : Fusieopvolging :=
  let u := b.uitkomst
  if !f.verdwijnend.any (·.nummer == b.inRechtspersoon) then .behoudt
  else if f.verdwijnend.any (fun p => p.nummer == b.inRechtspersoon && (f.viaLid4 p || f.eigenDochter p)) || f.vervaltDoor325 b || u.vervaltDoor330a || u.inEenHand333 || u.vervaltDoor333h ||
      b.aandelen.any (fun (aantal, nieuw, oud) => decide (aantal * nieuw < oud)) then .niets
  else .lidOfAandeelhouderVan (u.groepsmaatschappij333a.getD f.verkrijger.nummer)

/-- **Wie aandelen heeft in de bv die verdwijnt, krijgt aandelen in de bv die blijft**, behalve als hij er zo weinig heeft dat hij nog geen heel aandeel krijgt: bij één
nieuw voor drie oude is drie genoeg en twee niet. Slokt een stichting haar eigen bv op, dan krijgt niemand iets. -/
theorem art2_311_lid2_aandeelhouder : let f := fusieVoorbeeld; let b : Fusiebelang := { inRechtspersoon := 2, houder := 9, aandelen := some (3, 1, 3) }; let u (u : FusieBijzondereUitkomst) := f.opvolging { b with uitkomst := u }
    let s : Fusie := { partijen := [fusiePartij 1 .stichting [], fusiePartij 2 .beslotenVennootschap [1]], verkrijger := .partij 1 }
    let verenigingen : Fusie := { partijen := [fusiePartij 1 .vereniging [], fusiePartij 2 .vereniging [9]], verkrijger := .nieuw 3 .vereniging }
    f.opvolging b = .lidOfAandeelhouderVan 1 ∧ f.opvolging { b with aandelen := some (2, 1, 3) } = .niets ∧ f.opvolging { b with inRechtspersoon := 1, houder := 8 } = .behoudt ∧
    u { vervaltDoor330a := true } = .niets ∧ u { inEenHand333 := true } = .niets ∧ u { vervaltDoor333h := true } = .niets ∧
    u { groepsmaatschappij333a := some 5 } = .lidOfAandeelhouderVan 5 ∧ s.opvolging { b with houder := 1, aandelen := some (30, 1, 3) } = .niets ∧
    verenigingen.opvolging { inRechtspersoon := 2, houder := 9 } = .lidOfAandeelhouderVan 3 ∧ verenigingen.opvolging { inRechtspersoon := 1, houder := 8 } = .lidOfAandeelhouderVan 3 := by decide

/-- **Neemt een bv haar volle dochter over, dan komt er voor de aandelen in die dochter niets in de plaats.** Dat volgt uit wie de aandelen heeft; niemand hoeft het apart te zeggen. Heeft een ander ook een
aandeel, dan krijgt alleen die ander aandelen in de verkrijger. Hetzelfde geldt voor een vereniging waarvan een bv het enige lid is. -/
theorem art2_311_lid2_volleDochter : let f (v : Rechtsvorm) (h : List Nat) : Fusie := { partijen := [fusiePartij 1 .beslotenVennootschap [8], fusiePartij 2 v h], verkrijger := .partij 1 }
    let b (houder : Nat) : Fusiebelang := { inRechtspersoon := 2, houder }; let bv := Rechtsvorm.beslotenVennootschap
    (f bv [1]).opvolging (b 1) = .niets ∧ (f .vereniging [1]).opvolging (b 1) = .niets ∧ (f bv [1, 9]).opvolging (b 1) = .niets ∧ (f bv [1, 9]).opvolging (b 9) = .lidOfAandeelhouderVan 1 := by decide

/-- **Wie zelf bij de fusie verdwijnt, krijgt geen aandelen in de bv die overblijft.** Richten een moeder en haar dochter samen een nieuwe bv op, dan vervallen de aandelen van de moeder in de dochter (art. 2:325 lid 4); alleen de
aandeelhouder van de moeder krijgt nieuwe. Dat is ook zo als een stroman ze voor de moeder houdt, en voor de aandelen van een dochter in een kleindochter die allebei verdwijnen. Geeft een groepsmaatschappij de aandelen, dan vervallen ook de
hare. Een lidmaatschap van een vereniging is geen aandeel en vervalt zo niet. -/
theorem art2_311_lid2_houderFuseertZelf (b : Bool) : let bv := Rechtsvorm.beslotenVennootschap; let p (n : Nat) (v : Rechtsvorm) (h : List Nat) : Fusiepartij := fusiePartij n v h
    let na (f : Fusie) (van houder : Nat) (houding : Aandeelhouding) := f.opvolging { inRechtspersoon := van, houder, houding }; let nieuw : Fusie := { partijen := [p 1 bv [8], p 2 bv [1]], verkrijger := .nieuw 3 bv }
    let klein : Fusie := { partijen := [p 1 bv [8], p 2 bv [1], p 3 bv [2]], verkrijger := .partij 1 }; let verenigingen : Fusie := { partijen := [p 1 .vereniging [8], p 2 .vereniging [1, 9]], verkrijger := .nieuw 3 .vereniging }
    na nieuw 2 1 .eigenRekening = .niets ∧ na nieuw 1 8 .eigenRekening = .lidOfAandeelhouderVan 3 ∧ na nieuw 2 6 (.voorRekeningVan 1 b) = .niets ∧ na nieuw 2 6 .eigenRekening = .lidOfAandeelhouderVan 3 ∧
    na nieuw 2 1 (.voorRekeningVan 9 b) = .niets ∧ na klein 2 1 .eigenRekening = .niets ∧ na klein 3 2 .eigenRekening = .niets ∧ na klein 3 9 .eigenRekening = .lidOfAandeelhouderVan 1 ∧
    fusieVoorbeeld.opvolging { inRechtspersoon := 2, houder := 5, uitkomst := { groepsmaatschappij333a := some 5 } } = .niets ∧ fusieVoorbeeld.opvolging { inRechtspersoon := 2, houder := 5 } = .lidOfAandeelhouderVan 1 ∧
    na verenigingen 2 9 .eigenRekening = .lidOfAandeelhouderVan 3 ∧ verenigingen.vervaltDoor325 { inRechtspersoon := 2, houder := 1 } = false := by cases b <;> decide

/-! ## Het voorstel (art. 2:312) -/

/-- Wat een voorstel tot fusie vermeldt (art. 2:312 lid 2 en lid 4, tweede zin). -/
@[artikel "2:312" 2, artikel "2:312" 4]
inductive Fusievermelding where
  /-- a: "de rechtsvorm, naam en zetel", per fuserende rechtspersoon. -/
  | rechtsvormNaamEnZetel (partij : Nat)
  /-- b: de statuten van de verkrijger "zoals die luiden en zoals zij na de fusie zullen luiden". -/
  | statutenNu | statutenNaFusie
  /-- b: bij een nieuwe verkrijger "het ontwerp van de akte van oprichting". -/
  | ontwerpOprichtingsakte
  /-- c: rechten of vergoedingen (art. 2:320) voor wie bijzondere rechten heeft, "en met ingang van welk tijdstip". -/
  | rechtenBijzonderGerechtigden | ingangRechten
  /-- d: voordelen voor een bestuurder, commissaris of ander die bij de fusie is betrokken. -/
  | voordelen
  /-- e: de samenstelling van het bestuur en van de raad van commissarissen na de fusie. -/
  | bestuurNaFusie | raadNaFusie
  /-- f: per verdwijnende rechtspersoon vanaf wanneer de verkrijger haar cijfers verantwoordt (`art2_321_lid1_eindeBoekjaar`). -/
  | cijfersVanaf (partij : Nat)
  /-- g: maatregelen bij de overgang van lidmaatschap of aandeelhouderschap. -/
  | maatregelenLidmaatschap
  /-- h: voortzetting of beëindiging van werkzaamheden. -/
  | werkzaamheden
  /-- i: wie het besluit "in voorkomend geval" moeten goedkeuren. -/
  | goedkeurders
  /-- Lid 4: de invloed op de goodwill en op de uitkeerbare reserves van de verkrijger. -/
  | goodwill | uitkeerbareReserves
  deriving DecidableEq, Repr

/-- Feiten die bepalen of een vermelding nodig is. -/
@[artikel "2:312" 2]
structure Fusievoorstelfeiten where
  voordeelToegekend : Bool
  /-- "als er een raad van commissarissen zal zijn". -/
  raadNaFusie : Bool
  goedkeuringNodig : Bool
  /-- Art. 2:333 lid 2: alles is van één persoon en er worden geen aandelen toegekend (`Fusie.inEenHand`). -/
  inEenHand333 : Bool := false
  /-- Hoe de houders hun aandelen hebben, als dat niet voor eigen rekening is (`Fusie.alleBezit`). -/
  concern : Concern := ⟨[], []⟩
  /-- Art. 2:333a: de groepsmaatschappij die de aandelen toekent (`Fusie.groep`). -/
  groepsmaatschappij333a : Option Nat := none
  deriving DecidableEq, Repr

/-- Voor voorbeelden: geen voordelen, geen raad van commissarissen na de fusie en geen goedkeuring nodig. -/
def fusieVoorstelKaal : Fusievoorstelfeiten := { voordeelToegekend := false, raadNaFusie := false, goedkeuringNodig := false }

/-- Art. 2:312 lid 2 onder g: bij deze verdwijnende partij gaat er een lidmaatschap of aandeelhouderschap over: ten minste een houder krijgt er volgens art. 2:311 lid 2 iets voor in de plaats (`Fusie.opvolging`). Wie schadeloosstelling
gaat vragen of te weinig aandelen heeft, staat bij het voorstel nog niet vast en telt hier als iemand van wie het overgaat. Zijn er geen houders opgegeven, dan blijft de vermelding nodig. -/
@[artikel "2:312" 2, artikel "2:311" 2]
def Fusie.belangGaatOver (f : Fusie) (v : Fusievoorstelfeiten) (p : Fusiepartij) : Bool :=
  let belangen := (f.alleBezit v.concern).filter (·.van == p.nummer)
  p.vorm != .stichting && (belangen.isEmpty || belangen.any fun b => f.opvolging { inRechtspersoon := p.nummer, houder := b.houder, houding := b.houding
                                                                                   uitkomst := { inEenHand333 := v.inEenHand333, groepsmaatschappij333a := v.groepsmaatschappij333a } } != .niets)

/-- Art. 2:312 lid 2 onder a–i en lid 4, tweede zin: wat het voorstel in dit geval ten minste vermeldt. Goodwill en uitkeerbare reserves niet als alle fuserende
rechtspersonen verenigingen of stichtingen zijn. -/
@[artikel "2:312" 2, artikel "2:312" 4]
def Fusie.vermeldingen (f : Fusie) (v : Fusievoorstelfeiten) : List Fusievermelding :=
  let als (b : Bool) (ms : List Fusievermelding) := if b then ms else []
  f.partijen.map (.rechtsvormNaamEnZetel ·.nummer) ++
    (match f.verkrijger with | .partij _ => [.statutenNu, .statutenNaFusie] | .nieuw _ _ => [.ontwerpOprichtingsakte]) ++
    als (f.verdwijnend.any (!·.bijzonderGerechtigden.isEmpty)) [.rechtenBijzonderGerechtigden, .ingangRechten] ++ als v.voordeelToegekend [.voordelen] ++ [.bestuurNaFusie] ++ als v.raadNaFusie [.raadNaFusie] ++
    f.verdwijnend.map (.cijfersVanaf ·.nummer) ++ als (f.verdwijnend.any (f.belangGaatOver v)) [.maatregelenLidmaatschap] ++ [.werkzaamheden] ++ als v.goedkeuringNodig [.goedkeurders] ++
    als (!f.partijen.all fun p => [Rechtsvorm.vereniging, .stichting].contains p.vorm) [.goodwill, .uitkeerbareReserves]

/-- Art. 2:312: het voorstel is volledig, door alle besturen opgesteld, en getekend (`titel7VoorstelGetekend`). `os`: per partij de ondertekening, in dezelfde volgorde. -/
@[artikel "2:312" 1, artikel "2:312" 2, artikel "2:312" 3, artikel "2:312" 4]
def Fusie.voorstelInOrde (f : Fusie) (v : Fusievoorstelfeiten) (opgesteldDoor : List Nat) (inVoorstel : List Fusievermelding) (os : List Titel7Ondertekening) : Bool :=
  f.partijen.all (fun p => opgesteldDoor.contains p.nummer) && (f.vermeldingen v).all inVoorstel.contains && os.length == f.partijen.length &&
    titel7VoorstelGetekend (f.partijen.map (·.vorm)) os

/-- **Een voorstel van twee bv's zegt iets over goodwill en reserves, dat van twee verenigingen niet.** Twee stichtingen zwijgen ook over het lidmaatschap. Bij een
nieuwe rechtspersoon is er een ontwerpakte in plaats van statuten. -/
theorem art2_312_lid2_vermeldingen : let k := fusieVoorstelKaal; let metRecht : Fusie := { partijen := [fusiePartij 1 .stichting [], { fusiePartij 2 .stichting [] with bijzonderGerechtigden := [7] }], verkrijger := .nieuw 3 .stichting }; let f := fusieVoorbeeld; let g (v : Rechtsvorm) : Fusie := { partijen := [fusiePartij 1 v [], fusiePartij 2 v []], verkrijger := .nieuw 3 v }
    f.vermeldingen k = [.rechtsvormNaamEnZetel 1, .rechtsvormNaamEnZetel 2, .statutenNu, .statutenNaFusie, .bestuurNaFusie, .cijfersVanaf 2, .maatregelenLidmaatschap, .werkzaamheden, .goodwill, .uitkeerbareReserves] ∧
    (g .vereniging).vermeldingen k = [.rechtsvormNaamEnZetel 1, .rechtsvormNaamEnZetel 2, .ontwerpOprichtingsakte, .bestuurNaFusie, .cijfersVanaf 1, .cijfersVanaf 2, .maatregelenLidmaatschap, .werkzaamheden] ∧
    metRecht.vermeldingen { voordeelToegekend := true, raadNaFusie := true, goedkeuringNodig := true } = [.rechtsvormNaamEnZetel 1, .rechtsvormNaamEnZetel 2, .ontwerpOprichtingsakte, .rechtenBijzonderGerechtigden, .ingangRechten, .voordelen, .bestuurNaFusie, .raadNaFusie,
      .cijfersVanaf 1, .cijfersVanaf 2, .werkzaamheden, .goedkeurders] ∧
    ((g .cooperatie).vermeldingen k).contains .goodwill = true ∧ (g .stichting).vermeldingen k = [.rechtsvormNaamEnZetel 1, .rechtsvormNaamEnZetel 2, .ontwerpOprichtingsakte, .bestuurNaFusie, .cijfersVanaf 1, .cijfersVanaf 2, .werkzaamheden] := by decide

/-- **Waar niets overgaat, valt ook niets te regelen.** Slokt een stichting haar eigen bv op, of een bv haar volle dochter, dan zegt het voorstel niets over de overgang van aandelen. Heeft een ander ook een
aandeel, of verdwijnt er nog een vreemde bv, dan wel. Verdwijnt met de dochter ook een kleindochter, of zijn de aandelen op naam van een stroman van de verkrijger, dan gaat er nog steeds niets over. -/
theorem art2_312_lid2_g_overgang : let k := fusieVoorstelKaal; let p (n : Nat) (v : Rechtsvorm) (h : List Nat) : Fusiepartij := fusiePartij n v h; let bv := Rechtsvorm.beslotenVennootschap
    let g (ps : List Fusiepartij) (v : Fusievoorstelfeiten) := (({ partijen := ps, verkrijger := .partij 1 } : Fusie).vermeldingen v).contains .maatregelenLidmaatschap
    g [p 1 .stichting [], p 2 bv [1]] k = false ∧ g [p 1 bv [8], p 2 bv [1]] k = false ∧ g [p 1 bv [8], p 2 .vereniging [1]] k = false ∧ g [p 1 bv [8], p 2 bv [1, 9]] k = true ∧
    g [p 1 bv [8], p 2 bv [1], p 3 bv [9]] k = true ∧ g [p 1 bv [9], p 2 bv [9]] k = true ∧ g [p 1 bv [9], p 2 bv [9]] { k with inEenHand333 := true } = false ∧
    g [p 1 bv [8], p 2 bv [1], p 3 bv [2]] k = false ∧ g [p 1 bv [8], p 2 bv [1], p 3 bv [2, 9]] k = true ∧ g [p 1 bv [8], p 2 bv [6]] { k with concern := ⟨[], [{ houder := 6, van := 2, houding := .voorRekeningVan 1 true }]⟩ } = false ∧
    g [p 1 bv [8], p 2 bv [6]] k = true ∧ g [p 1 bv [8], p 2 bv [5]] { k with groepsmaatschappij333a := some 5 } = false := by decide

/-- **Vergeet het voorstel één vereist punt, dan is het niet volledig.** Ook één bestuur dat niet meedeed of één ontbrekende ondertekening is een fout. -/
theorem art2_312_voorstel (m : Fusievermelding) (h : m ∈ fusieVoorbeeld.vermeldingen fusieVoorstelKaal) : let f := fusieVoorbeeld; let k := fusieVoorstelKaal; let alle := f.vermeldingen k; let t : Titel7Ondertekening := ⟨[4], [(4, .gezet)], none⟩
    f.voorstelInOrde k [1, 2] alle [t, t] = true ∧ f.voorstelInOrde k [1, 2] (alle.filter (· != m)) [t, t] = false ∧ f.voorstelInOrde k [1] alle [t, t] = false ∧
    f.voorstelInOrde k [1, 2] alle [t] = false ∧ f.voorstelInOrde k [1, 2] alle [t, ⟨[4], [(4, .ontbreekt false)], none⟩] = false := by
  have h' : m ∈ [Fusievermelding.rechtsvormNaamEnZetel 1, .rechtsvormNaamEnZetel 2, .statutenNu, .statutenNaFusie, .bestuurNaFusie, .cijfersVanaf 2, .maatregelenLidmaatschap, .werkzaamheden, .goodwill, .uitkeerbareReserves] := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## De toelichting (art. 2:313 lid 1, 3 en 4) -/

/-- Art. 2:313 lid 4 en 2:315 lid 3: "de leden of aandeelhouders van de fuserende rechtspersonen" stemmen in: allemaal, van elke partij. Een stichting heeft ze niet en telt niet mee; zijn er alleen
stichtingen, dan kan niemand instemmen. `instemmers`: wie instemde. -/
@[artikel "2:313" 4, artikel "2:315" 3]
def fusieAllenStemmenIn (partijen : List Fusiepartij) (instemmers : List Nat) : Bool :=
  let met := partijen.filter (·.vorm != .stichting)
  !met.isEmpty && met.all fun p => !p.houders.isEmpty && p.houders.all instemmers.contains

/-- **Eén van de twee aandeelhouders is niet allemaal.** Ook de aandeelhouders van de andere bv moeten instemmen, en het ja van een buitenstaander telt niet. Bij twee stichtingen kan niemand instemmen. -/
theorem art2_313_lid4_allen : let p (n : Nat) (v : Rechtsvorm) (h : List Nat) : Fusiepartij := fusiePartij n v h; let bv := Rechtsvorm.beslotenVennootschap; let twee := [p 1 bv [8], p 2 bv [9, 10]]
    fusieAllenStemmenIn twee [8, 9, 10] = true ∧ fusieAllenStemmenIn twee [8, 9] = false ∧ fusieAllenStemmenIn twee [9, 10] = false ∧ fusieAllenStemmenIn twee [8, 9, 11] = false ∧ fusieAllenStemmenIn twee [] = false ∧
    fusieAllenStemmenIn [p 1 bv [8], p 2 bv []] [8] = false ∧ fusieAllenStemmenIn [p 1 .stichting [], p 2 bv [1]] [1] = true ∧ fusieAllenStemmenIn [p 1 .stichting [], p 2 bv [1]] [] = false ∧
    fusieAllenStemmenIn [p 1 .stichting [], p 2 .stichting []] [8] = false := by decide

-- De mededelingen van art. 2:327 horen bij afdeling 3 (`FusieVennootschap.lean`), maar staan in dezelfde toelichting.

/-- Wat het bestuur over de ruilverhouding meedeelt. Een methode heeft een naam. -/
@[artikel "2:327"]
inductive Titel7Ruilmededeling where
  /-- a: "volgens welke methode of methoden". -/
  | methode (naam : String)
  /-- b: "of deze methode of methoden in het gegeven geval passen". -/
  | past (naam : String)
  /-- c: "tot welke waardering elke gebruikte methode leidt". -/
  | waardering (naam : String)
  /-- d: of het "betrekkelijke gewicht van de methoden in het maatschappelijke verkeer als aanvaardbaar kan worden beschouwd". -/
  | gewicht
  /-- e: "welke bijzondere moeilijkheden er eventueel zijn geweest". -/
  | moeilijkheden
  deriving DecidableEq, Repr

/-- De toelichting van het bestuur van één partij. -/
@[artikel "2:313" 1, artikel "2:327"]
structure Fusietoelichting where
  schriftelijk : Bool := false
  onderdelen : List Titel7Toelichtingsonderdeel := []
  /-- De methoden waarmee de ruilverhouding is vastgesteld, en of er bijzondere moeilijkheden waren. -/
  methoden : List String := []
  /-- `none`: niet opgegeven, en dan is de toelichting niet volledig (`titel7RuilmededelingenVolledig`). -/
  bijzondereMoeilijkheden : Option Bool := none
  /-- Wat de toelichting over de ruilverhouding zegt. -/
  overRuil : List Titel7Ruilmededeling := []
  deriving DecidableEq, Repr

/-- Art. 2:313 lid 1, 3 en 4: het bestuur van partij `p` moet een toelichting geven. Niet voor een verdwijnende partij "In de gevallen van de artikelen 310 lid 4 en
333", "tenzij anderen dan de verkrijgende rechtspersoon een bijzonder recht" tegenover haar hebben (`Fusiepartij.bijzonderGerechtigden`), en niet als allen instemmen. -/
@[artikel "2:313" 1, artikel "2:313" 3, artikel "2:313" 4]
def art2_313_toelichtingNodig (f : Fusie) (p : Fusiepartij) (u : FusieBijzondereUitkomst) (instemmers : List Nat) : Bool :=
  !fusieAllenStemmenIn f.partijen instemmers &&
    !(f.verdwijnend.contains p && (f.viaLid4 p || f.eigenDochter p || u.inEenHand333) && p.bijzonderGerechtigden.all (· == f.verkrijger.nummer))

/-- **Slokt een stichting haar eigen bv op, dan legt de bv niets uit en de stichting wel.** Dat geldt ook voor een bv die haar volle dochter overneemt. Heeft iemand anders een winstrecht in die bv, dan moet de
bv het toch uitleggen. Eén aandeelhouder die niet instemt, houdt de toelichting verplicht; twee stichtingen zonder leden moeten haar altijd geven. Stemt de stichting als enige aandeelhouder van haar bv in, dan
hoeft naar de letter van lid 4 ook zij niets uit te leggen. -/
theorem art2_313_lid3_4_uitleg : let st (n : Nat) : Fusiepartij := fusiePartij n .stichting []; let bv (n h : Nat) : Fusiepartij := fusiePartij n .beslotenVennootschap [h]
    let f (a b : Fusiepartij) : Fusie := { partijen := [a, b], verkrijger := .partij 1 }; let s := f (st 1) (bv 2 1); let d := f (bv 1 8) (bv 2 1); let v := f (bv 1 8) (bv 2 9); let n := art2_313_toelichtingNodig
    let recht (a : Fusiepartij) (g : List Nat) := let b := { bv 2 1 with bijzonderGerechtigden := g }; n (f a b) b {} []
    n s (bv 2 1) {} [] = false ∧ n s (st 1) {} [] = true ∧ recht (st 1) [1] = false ∧ recht (st 1) [1, 5] = true ∧
    n d (bv 2 1) {} [] = false ∧ n d (bv 1 8) {} [] = true ∧ recht (bv 1 8) [5] = true ∧
    n v (bv 2 9) {} [] = true ∧ n v (bv 2 9) { inEenHand333 := true } [] = false ∧ n v (bv 1 8) { inEenHand333 := true } [] = true ∧
    n v (bv 2 9) {} [8, 9] = false ∧ n v (bv 2 9) {} [9] = true ∧ n s (st 1) {} [1] = false ∧ n (f (st 1) (st 2)) (st 1) {} [8] = true := by decide

/-- **Heeft iemand een winstrecht in de bv die verdwijnt, dan staat dat in het voorstel én legt die bv de fusie uit.** Dat staat op één plek, bij de bv zelf: het voorstel kan het niet noemen terwijl de toelichting ervan uitgaat dat
er niemand is. Is het recht van de verkrijger, dan noemt het voorstel het wel, maar hoeft de toelichting niet. Een bijzonder recht tegenover de bv die blijft, telt voor geen van beide. -/
theorem art2_312_313_eenBron : let f (een twee : List Nat) : Fusie := { partijen := [{ fusiePartij 1 .beslotenVennootschap [8] with bijzonderGerechtigden := een }, { fusiePartij 2 .beslotenVennootschap [1] with bijzonderGerechtigden := twee }], verkrijger := .partij 1 }
    let zegt (een twee : List Nat) := (((f een twee).vermeldingen fusieVoorstelKaal).contains .rechtenBijzonderGerechtigden, (f een twee).verdwijnend.any fun p => art2_313_toelichtingNodig (f een twee) p {} [])
    zegt [] [5] = (true, true) ∧ zegt [] [] = (false, false) ∧ zegt [] [1] = (true, false) ∧ zegt [5] [] = (false, false) := by decide

/-! ## Pandrecht, vruchtgebruik en bijzondere rechten (art. 2:319 en 2:320) -/

/-- Wat voor een lidmaatschap, aandelen of een bijzonder recht in de plaats komt. -/
@[artikel "2:319" 1, artikel "2:320" 1]
inductive FusieInDePlaats where
  | lidmaatschapOfAandelen (van : Nat)
  /-- Een bijbetaling, schadeloosstelling of andere vordering in geld. -/
  | geld (bedrag : Nat)
  /-- Een gelijkwaardig bijzonder recht in de verkrijger. -/
  | bijzonderRecht
  deriving DecidableEq, Repr

/-- Wat een pandhouder of vruchtgebruiker na de fusie heeft. -/
@[artikel "2:319" 1, artikel "2:319" 2, artikel "2:320" 3]
inductive FusieBeperktRecht where
  /-- Lid 1: zijn recht gaat over op wat in de plaats komt. -/
  | gaatOverOp (wat : List FusieInDePlaats)
  /-- Lid 2: er komt niets in de plaats; de verkrijger moet "een gelijkwaardige vervanging geven". -/
  | gelijkwaardigeVervanging
  deriving DecidableEq, Repr

/-- Art. 2:319 lid 1 en 2, en 2:320 lid 3: pandrecht en vruchtgebruik "gaan over op hetgeen daarvoor in de plaats treedt"; treedt er niets in de plaats, dan moet de
verkrijger een gelijkwaardige vervanging geven. -/
@[artikel "2:319" 1, artikel "2:319" 2, artikel "2:320" 3]
def art2_319_beperktRecht (inDePlaats : List FusieInDePlaats) : FusieBeperktRecht := if inDePlaats.isEmpty then .gelijkwaardigeVervanging else .gaatOverOp inDePlaats

/-- Wat voor een belang in een verdwijnende rechtspersoon in de plaats komt, met het geld dat de houder krijgt. `none`: het belang blijft zoals het was. -/
@[artikel "2:319" 1]
def Fusieopvolging.inDePlaats (o : Fusieopvolging) (geld : Nat) : Option (List FusieInDePlaats) :=
  let bij := if geld = 0 then [] else [.geld geld]
  match o with
  | .behoudt => none
  | .lidOfAandeelhouderVan n => some (.lidmaatschapOfAandelen n :: bij)
  | .niets => some bij

/-- Wat de verkrijger aanbiedt aan wie een bijzonder recht had. -/
@[artikel "2:320" 1]
inductive Fusieaanbod where
  | recht (gelijkwaardig : Bool)
  | schadeloosstelling (bedrag : Nat)
  | niets
  deriving DecidableEq, Repr

/-- Art. 2:320 lid 1: deze verkrijger moet de houder van een bijzonder recht jegens `n` een aanbod doen. -/
@[artikel "2:320" 1]
def art2_320_lid1_geldt (f : Fusie) (n : Nat) (alsLidOfAandeelhouder : Bool) : Bool := f.verdwijnend.any (·.nummer == n) && !alsLidOfAandeelhouder

/-- De deskundigen die de schadeloosstelling bepalen. -/
@[artikel "2:320" 2]
structure Fusiedeskundigen where
  /-- "een of meer onafhankelijke deskundigen": per deskundige of hij onafhankelijk is. -/
  onafhankelijk : List Bool := []
  /-- "ten verzoeke van de meest gerede partij". -/
  opVerzoekVanPartij : Bool := false
  /-- "door de voorzieningenrechter van de rechtbank van het arrondissement waarin de woonplaats van de verkrijgende rechtspersoon is gelegen". -/
  doorVoorzieningenrechter : Bool := false
  arrondissementVerkrijger : Bool := false
  bedrag : Nat
  deriving DecidableEq, Repr

/-- Art. 2:320 lid 2: de hoogte van de schadeloosstelling: wat partijen afspreken, en "bij gebreke van overeenstemming" wat de deskundigen bepalen. -/
@[artikel "2:320" 2]
def art2_320_lid2_bedrag (overeengekomen : Option Nat) (d : Option Fusiedeskundigen) : Option Nat :=
  overeengekomen.or ((d.filter fun d => !d.onafhankelijk.isEmpty && d.onafhankelijk.all id && d.opVerzoekVanPartij && d.doorVoorzieningenrechter && d.arrondissementVerkrijger).map (·.bedrag))

/-- Art. 2:320 lid 1 en 2: "Hij die, anders dan als lid of aandeelhouder, een bijzonder recht jegens een verdwijnende rechtspersoon heeft", krijgt "een gelijkwaardig recht in de
verkrijgende rechtspersoon … of schadeloosstelling". `vastgesteld`: de hoogte van die schadeloosstelling (`art2_320_lid2_bedrag`); minder is niet genoeg, en zonder vastgesteld bedrag is er nog geen
schadeloosstelling. Uitkomst: wat in de plaats komt; `none`: het aanbod voldoet niet. -/
@[artikel "2:320" 1, artikel "2:320" 2]
def Fusieaanbod.inDePlaats (vastgesteld : Option Nat) : Fusieaanbod → Option FusieInDePlaats
  | .recht true => some .bijzonderRecht
  | .schadeloosstelling b => if vastgesteld.any (· ≤ b) then some (.geld b) else none
  | .recht false | .niets => none

/-- **Stellen de deskundigen 800 euro vast, dan is een aanbod van 0 of 799 geen schadeloosstelling.** Spreken partijen samen 500 af, dan is dat genoeg. Zolang er niets is afgesproken of vastgesteld, voldoet geen
enkel bedrag. -/
theorem art2_320_lid2_genoeg : let d : Fusiedeskundigen := { onafhankelijk := [true], opVerzoekVanPartij := true, doorVoorzieningenrechter := true, arrondissementVerkrijger := true, bedrag := 800 }; let na (afspraak : Option Nat) (d : Option Fusiedeskundigen) (b : Nat) := (Fusieaanbod.schadeloosstelling b).inDePlaats (art2_320_lid2_bedrag afspraak d)
    na none (some d) 800 = some (.geld 800) ∧ na none (some d) 799 = none ∧ na none (some d) 0 = none ∧ na (some 500) (some d) 500 = some (.geld 500) ∧ na (some 500) none 499 = none ∧
    na none none 800 = none ∧ na none (some { d with onafhankelijk := [false] }) 800 = none := by decide

/-- **Had de bank pandrecht op aandelen in de verdwenen bv, dan heeft zij dat nu op de nieuwe aandelen en het geld.** Krijgt de aandeelhouder niets, dan moet de
verkrijger de bank iets gelijkwaardigs geven. Een pandrecht op aandelen in de verkrijger verandert niet. -/
theorem art2_319_bank : let f := fusieVoorbeeld; let na (b : Fusiebelang) (geld : Nat) := ((f.opvolging b).inDePlaats geld).map art2_319_beperktRecht
    na { inRechtspersoon := 2, houder := 9, aandelen := some (3, 1, 1) } 0 = some (.gaatOverOp [.lidmaatschapOfAandelen 1]) ∧ na { inRechtspersoon := 2, houder := 9, aandelen := some (3, 1, 1) } 50 = some (.gaatOverOp [.lidmaatschapOfAandelen 1, .geld 50]) ∧
    na { inRechtspersoon := 2, houder := 9, aandelen := some (1, 1, 3) } 0 = some .gelijkwaardigeVervanging ∧ na { inRechtspersoon := 2, houder := 9, aandelen := some (1, 1, 3) } 20 = some (.gaatOverOp [.geld 20]) ∧
    na { inRechtspersoon := 1, houder := 8 } 0 = none := by decide

/-- **Wie een recht op een deel van de winst van de verdwenen bv had, krijgt een even goed recht of geld.** Over het bedrag beslissen zij samen, en anders onafhankelijke
deskundigen die de voorzieningenrechter benoemt. Een pandrecht op dat winstrecht gaat mee. Wie alleen aandeelhouder is, heeft hier niets aan. -/
theorem art2_320_winstrecht (b : Nat) : let f := fusieVoorbeeld; let d : Fusiedeskundigen := { onafhankelijk := [true], opVerzoekVanPartij := true, doorVoorzieningenrechter := true, arrondissementVerkrijger := true, bedrag := 800 }
    art2_320_lid1_geldt f 2 false = true ∧ art2_320_lid1_geldt f 2 true = false ∧ art2_320_lid1_geldt f 1 false = false ∧
    (Fusieaanbod.recht true).inDePlaats none = some .bijzonderRecht ∧ (Fusieaanbod.recht false).inDePlaats (some b) = none ∧ Fusieaanbod.niets.inDePlaats (some b) = none ∧
    ((Fusieaanbod.schadeloosstelling b).inDePlaats (some b)).map (fun x => art2_319_beperktRecht [x]) = some (.gaatOverOp [.geld b]) ∧
    art2_320_lid2_bedrag (some b) (some d) = some b ∧ art2_320_lid2_bedrag none (some d) = some 800 ∧ art2_320_lid2_bedrag none none = none ∧
    art2_320_lid2_bedrag none (some { d with onafhankelijk := [] }) = none ∧ art2_320_lid2_bedrag none (some { d with onafhankelijk := [true, false] }) = none ∧
    art2_320_lid2_bedrag none (some { d with opVerzoekVanPartij := false }) = none ∧ art2_320_lid2_bedrag none (some { d with doorVoorzieningenrechter := false }) = none ∧
    art2_320_lid2_bedrag none (some { d with arrondissementVerkrijger := false }) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [Fusieaanbod.inDePlaats, art2_319_beperktRecht], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## De jaarrekening (art. 2:321 lid 1 en 2) -/

/-- Art. 2:321 lid 1: op het tijdstip met ingang waarvan de verkrijger de cijfers van een verdwijnende rechtspersoon verantwoordt, "is het laatste boekjaar van die
verdwijnende rechtspersoon geëindigd". Uitkomst: de laatste dag van dat boekjaar. -/
@[artikel "2:321" 1]
def art2_321_lid1_eindeBoekjaar (verantwoordingVanaf : Dag) : Dag := verantwoordingVanaf - 1

/-- Art. 2:321 lid 2: wie op dag `op` de verplichtingen rond de jaarrekening van rechtspersoon `n` heeft: "na de fusie … de verkrijgende rechtspersoon". -/
@[artikel "2:321" 2]
def art2_321_lid2_plichtige (f : Fusie) (n : Nat) (vanKracht op : Dag) : Nat := if f.verdwijnend.any (·.nummer == n) && decide (vanKracht ≤ op) then f.verkrijger.nummer else n

/-- **Neemt de verkrijger de cijfers over vanaf 1 januari 2026, dan liep het laatste boekjaar van de ander tot en met 31 december 2025.** Werkt de fusie pas vanaf 1 mei,
dan is de verkrijger vanaf die dag verantwoordelijk voor de jaarrekening over 2025, en tot die tijd de ander zelf. -/
theorem art2_321_lid1_2_boekjaar : let f := fusieVoorbeeld; let mei := Datum.nr ⟨2026, 5, 1⟩
    art2_321_lid1_eindeBoekjaar (Datum.nr ⟨2026, 1, 1⟩) = Datum.nr ⟨2025, 12, 31⟩ ∧ art2_321_lid2_plichtige f 2 mei (mei - 1) = 2 ∧ art2_321_lid2_plichtige f 2 mei mei = 1 ∧
    art2_321_lid2_plichtige f 1 mei mei = 1 ∧ art2_321_lid2_plichtige f 4 mei mei = 4 := by decide +kernel

end Wetgeving.BurgerlijkWetboek
