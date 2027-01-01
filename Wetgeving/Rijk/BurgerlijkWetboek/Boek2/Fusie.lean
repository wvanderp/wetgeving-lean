import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Herstructurering

/-!
# Burgerlijk Wetboek Boek 2, titel 7 afdeling 2: fusie, wie, wat en gevolgen (art. 2:309–2:313 en 2:319–2:321)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Wat fusie met splitsing deelt, staat in `Herstructurering.lean` en `HerstructureringBesluit.lean`: daar staan ook art. 2:308, 2:312 lid 3 en 4 (ondertekening), 2:313
lid 2 en 5 (verse cijfers), 2:321 lid 3 en 4 en 2:322. Stukken, verzet, besluit, akte en vernietiging (art. 2:314–2:318 en 2:323) staan in `Fusiebesluit.lean`.
Art. 2:313a, 2:317a, 2:323a en 2:323b zijn vervallen.

Art. 2:311 lid 2 en 2:313 lid 3 verwijzen naar art. 2:325 lid 4, 2:330a, 2:333, 2:333a (afdeling 3) en 2:333h lid 2 (afdeling 3A). Hun uitkomst komt op één plek
binnen: `FusieBijzondereUitkomst`.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:312 lid 2 onder c, d en i: is er niemand met een bijzonder recht, niemand met een voordeel of geen goedkeuring nodig, dan hoeft het voorstel daarover
  niets te zeggen. Andere lezing: het voorstel vermeldt dan dat er niets is.
- Art. 2:312 lid 2 onder g: maatregelen over lidmaatschap of aandeelhouderschap zijn alleen te vermelden als een verdwijnende rechtspersoon leden of aandeelhouders
  heeft, dus niet als er alleen stichtingen verdwijnen.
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
  organisatie : Organisatie := fusieOrganisatie
  vanAppartementseigenaars : Bool := false
  toestand : Titel7Toestand := {}
  /-- De leden of aandeelhouders, ieder één keer. -/
  houders : List Nat := []
  deriving DecidableEq, Repr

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
def fusieVoorbeeld : Fusie := { partijen := [{ nummer := 1, vorm := .beslotenVennootschap, houders := [8] }, { nummer := 2, vorm := .beslotenVennootschap, houders := [9] }], verkrijger := .partij 1 }

/-- **Neemt de ene bv de andere over, dan krijgt zij ook haar schulden, en de andere bestaat niet meer.** Richten zij samen een nieuwe op, dan verdwijnen zij
allebei. Alleen kun je niet fuseren, en wie niet meedoet, kan niet verkrijgen. -/
theorem art2_309_311_overgang : let f := fusieVoorbeeld; let g : Fusie := { f with verkrijger := .nieuw 3 .naamlozeVennootschap }
    let v (n : Nat) := if n = 1 then ["pand"] else if n = 2 then ["voorraad", "schuld"] else if n = 4 then ["auto"] else []
    art2_309_isFusie f = true ∧ art2_309_isFusie g = true ∧ art2_309_isFusie { f with partijen := f.partijen.take 1 } = false ∧ art2_309_isFusie { f with verkrijger := .partij 7 } = false ∧
    art2_309_isFusie { f with verkrijger := .nieuw 2 .beslotenVennootschap } = false ∧ art2_309_isFusie { f with partijen := f.partijen ++ f.partijen } = false ∧
    f.vermogenNa v 1 = ["pand", "voorraad", "schuld"] ∧ f.vermogenNa v 2 = [] ∧ f.vermogenNa v 4 = ["auto"] ∧ g.vermogenNa v 3 = ["pand", "voorraad", "schuld"] ∧ g.vermogenNa v 1 = [] ∧
    f.verdwijnend.map (·.nummer) = [2] ∧ g.verdwijnend.map (·.nummer) = [1, 2] := by decide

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
theorem art2_310_vormen_gevallen : let f (a b : Rechtsvorm) (houders : List Nat) : Fusie := { partijen := [{ nummer := 1, vorm := a }, { nummer := 2, vorm := b, houders }], verkrijger := .partij 1 }
    let n (a b c : Rechtsvorm) : Fusie := { f a b [1] with verkrijger := .nieuw 3 c }
    (f .beslotenVennootschap .naamlozeVennootschap [9]).toegestaan = true ∧ (f .vereniging .vereniging [7, 8]).toegestaan = true ∧ (f .stichting .stichting []).toegestaan = true ∧
    [Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij, .stichting].all (fun v => (f v .beslotenVennootschap [1]).toegestaan && (f v .naamlozeVennootschap [1]).toegestaan) = true ∧
    [Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij].all (fun v => (f .stichting v [1]).toegestaan && (f .beslotenVennootschap v [1]).toegestaan && (f .naamlozeVennootschap v [1]).toegestaan) = true ∧
    (f .stichting .beslotenVennootschap [1, 9]).toegestaan = false ∧ (f .stichting .beslotenVennootschap []).toegestaan = false ∧ (f .beslotenVennootschap .vereniging [1, 9]).toegestaan = false ∧
    (f .beslotenVennootschap .stichting [1]).toegestaan = false ∧ (f .vereniging .stichting [1]).toegestaan = false ∧ (f .vereniging .cooperatie [1]).toegestaan = false ∧
    (n .beslotenVennootschap .naamlozeVennootschap .beslotenVennootschap).toegestaan = true ∧ (n .vereniging .vereniging .stichting).toegestaan = false ∧
    (n .stichting .beslotenVennootschap .stichting).toegestaan = false ∧
    ({ partijen := [{ nummer := 1, vorm := .beslotenVennootschap }, { nummer := 2, vorm := .vereniging, houders := [1] }, { nummer := 3, vorm := .vereniging, houders := [9] }], verkrijger := .partij 1 } : Fusie).toegestaan = false := by decide

/-- **Is één partij failliet, of ontbonden en al aan het uitkeren, dan gaat de hele fusie niet door**, wie van beiden het ook is. Een club zonder notaris en een
vereniging van eigenaars kunnen ook niet meedoen. -/
theorem art2_310_lid5_6_eenPartij : let f := fusieVoorbeeld
    let met (i : Nat) (t : Titel7Toestand) : Fusie := { f with partijen := f.partijen.map fun p => if p.nummer = i then { p with toestand := t } else p }
    let ver (p : Fusiepartij) : Fusie := { partijen := [{ nummer := 1, vorm := .vereniging }, p], verkrijger := .partij 1 }
    f.toegestaan = true ∧ (met 1 { insolventie := .faillissement }).toegestaan = false ∧ (met 2 { insolventie := .surseance }).toegestaan = false ∧ (met 2 { ontbonden := true }).toegestaan = true ∧
    (met 2 { ontbonden := true, uitkeringUitVereffening := true }).toegestaan = false ∧ (ver { nummer := 2, vorm := .vereniging }).toegestaan = true ∧
    (ver { nummer := 2, vorm := .vereniging, vanAppartementseigenaars := true }).toegestaan = false ∧
    (ver { nummer := 2, vorm := .vereniging, organisatie := { fusieOrganisatie with notarieleAkte := false } }).toegestaan = false ∧
    { f with verkrijger := .partij 7 }.toegestaan = false := by decide

/-! ## De leden en aandeelhouders (art. 2:311 lid 2) -/

/-- De uitkomst van artikelen uit afdeling 3 en 3A voor de aandelen van één houder in een verdwijnende vennootschap. Dit is de enige plek waar die artikelen hier
binnenkomen. -/
@[artikel "2:311" 2]
structure FusieBijzondereUitkomst where
  /-- Art. 2:325 lid 4: het aandeel wordt gehouden door of voor rekening van een fuserende vennootschap en vervalt. -/
  vervaltDoor325 : Bool := false
  /-- Art. 2:330a lid 3: de houder van een winstrecht- of stemrechtloos aandeel vroeg schadeloosstelling, en het aandeel vervalt. -/
  vervaltDoor330a : Bool := false
  /-- Art. 2:333 lid 1 of 2: de verkrijger houdt alle aandelen of is het enige lid, of één houder heeft alles en er worden geen aandelen toegekend. -/
  geval333 : Bool := false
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

/-- Art. 2:311 lid 2: leden of aandeelhouders van de verdwijnende rechtspersonen "worden door de fusie lid of aandeelhouder van de verkrijgende", behalve in de gevallen
van art. 2:310 lid 4 en van afdeling 3 en 3A, "of wanneer krachtens de ruilverhouding … zelfs geen recht bestaat op een enkel aandeel". -/
@[artikel "2:311" 2]
def Fusie.opvolging (f : Fusie) (b : Fusiebelang) : Fusieopvolging :=
  let u := b.uitkomst
  if !f.verdwijnend.any (·.nummer == b.inRechtspersoon) then .behoudt
  else if f.verdwijnend.any (fun p => p.nummer == b.inRechtspersoon && f.viaLid4 p) || u.vervaltDoor325 || u.vervaltDoor330a || u.geval333 || u.vervaltDoor333h ||
      b.aandelen.any (fun (aantal, nieuw, oud) => decide (aantal * nieuw < oud)) then .niets
  else .lidOfAandeelhouderVan (u.groepsmaatschappij333a.getD f.verkrijger.nummer)

/-- **Wie aandelen heeft in de bv die verdwijnt, krijgt aandelen in de bv die blijft**, behalve als hij er zo weinig heeft dat hij nog geen heel aandeel krijgt: bij één
nieuw voor drie oude is drie genoeg en twee niet. Slokt een stichting haar eigen bv op, dan krijgt niemand iets. -/
theorem art2_311_lid2_aandeelhouder : let f := fusieVoorbeeld; let b : Fusiebelang := { inRechtspersoon := 2, aandelen := some (3, 1, 3) }; let u (u : FusieBijzondereUitkomst) := f.opvolging { b with uitkomst := u }
    let s : Fusie := { partijen := [{ nummer := 1, vorm := .stichting }, { nummer := 2, vorm := .beslotenVennootschap, houders := [1] }], verkrijger := .partij 1 }
    let verenigingen : Fusie := { partijen := [{ nummer := 1, vorm := .vereniging }, { nummer := 2, vorm := .vereniging, houders := [9] }], verkrijger := .nieuw 3 .vereniging }
    f.opvolging b = .lidOfAandeelhouderVan 1 ∧ f.opvolging { b with aandelen := some (2, 1, 3) } = .niets ∧ f.opvolging { b with inRechtspersoon := 1 } = .behoudt ∧
    u { vervaltDoor325 := true } = .niets ∧ u { vervaltDoor330a := true } = .niets ∧ u { geval333 := true } = .niets ∧ u { vervaltDoor333h := true } = .niets ∧
    u { groepsmaatschappij333a := some 5 } = .lidOfAandeelhouderVan 5 ∧ s.opvolging { b with aandelen := some (30, 1, 3) } = .niets ∧
    verenigingen.opvolging { inRechtspersoon := 2 } = .lidOfAandeelhouderVan 3 ∧ verenigingen.opvolging { inRechtspersoon := 1 } = .lidOfAandeelhouderVan 3 := by decide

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
  /-- Iemand heeft anders dan als lid of aandeelhouder een bijzonder recht jegens een verdwijnende rechtspersoon. -/
  bijzondereRechten : Bool := false
  voordeelToegekend : Bool := false
  /-- "als er een raad van commissarissen zal zijn". -/
  raadNaFusie : Bool := false
  goedkeuringNodig : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:312 lid 2 onder a–i en lid 4, tweede zin: wat het voorstel in dit geval ten minste vermeldt. Goodwill en uitkeerbare reserves niet als alle fuserende
rechtspersonen verenigingen of stichtingen zijn. -/
@[artikel "2:312" 2, artikel "2:312" 4]
def Fusie.vermeldingen (f : Fusie) (v : Fusievoorstelfeiten) : List Fusievermelding :=
  let als (b : Bool) (ms : List Fusievermelding) := if b then ms else []
  f.partijen.map (.rechtsvormNaamEnZetel ·.nummer) ++
    (match f.verkrijger with | .partij _ => [.statutenNu, .statutenNaFusie] | .nieuw _ _ => [.ontwerpOprichtingsakte]) ++
    als v.bijzondereRechten [.rechtenBijzonderGerechtigden, .ingangRechten] ++ als v.voordeelToegekend [.voordelen] ++ [.bestuurNaFusie] ++ als v.raadNaFusie [.raadNaFusie] ++
    f.verdwijnend.map (.cijfersVanaf ·.nummer) ++ als (f.verdwijnend.any (·.vorm != .stichting)) [.maatregelenLidmaatschap] ++ [.werkzaamheden] ++ als v.goedkeuringNodig [.goedkeurders] ++
    als (!f.partijen.all fun p => [Rechtsvorm.vereniging, .stichting].contains p.vorm) [.goodwill, .uitkeerbareReserves]

/-- Art. 2:312: het voorstel is volledig, door alle besturen opgesteld, en getekend (`titel7VoorstelGetekend`). `os`: per partij de ondertekening, in dezelfde volgorde. -/
@[artikel "2:312" 1, artikel "2:312" 2, artikel "2:312" 3, artikel "2:312" 4]
def Fusie.voorstelInOrde (f : Fusie) (v : Fusievoorstelfeiten) (opgesteldDoor : List Nat) (inVoorstel : List Fusievermelding) (os : List Titel7Ondertekening) : Bool :=
  f.partijen.all (fun p => opgesteldDoor.contains p.nummer) && (f.vermeldingen v).all inVoorstel.contains && os.length == f.partijen.length &&
    titel7VoorstelGetekend (f.partijen.map (·.vorm)) os

/-- **Een voorstel van twee bv's zegt iets over goodwill en reserves, dat van twee verenigingen niet.** Twee stichtingen zwijgen ook over het lidmaatschap. Bij een
nieuwe rechtspersoon is er een ontwerpakte in plaats van statuten. -/
theorem art2_312_lid2_vermeldingen : let f := fusieVoorbeeld; let g (v : Rechtsvorm) : Fusie := { partijen := [{ nummer := 1, vorm := v }, { nummer := 2, vorm := v }], verkrijger := .nieuw 3 v }
    f.vermeldingen {} = [.rechtsvormNaamEnZetel 1, .rechtsvormNaamEnZetel 2, .statutenNu, .statutenNaFusie, .bestuurNaFusie, .cijfersVanaf 2, .maatregelenLidmaatschap, .werkzaamheden, .goodwill, .uitkeerbareReserves] ∧
    (g .vereniging).vermeldingen {} = [.rechtsvormNaamEnZetel 1, .rechtsvormNaamEnZetel 2, .ontwerpOprichtingsakte, .bestuurNaFusie, .cijfersVanaf 1, .cijfersVanaf 2, .maatregelenLidmaatschap, .werkzaamheden] ∧
    (g .stichting).vermeldingen ⟨true, true, true, true⟩ = [.rechtsvormNaamEnZetel 1, .rechtsvormNaamEnZetel 2, .ontwerpOprichtingsakte, .rechtenBijzonderGerechtigden, .ingangRechten, .voordelen, .bestuurNaFusie, .raadNaFusie,
      .cijfersVanaf 1, .cijfersVanaf 2, .werkzaamheden, .goedkeurders] ∧
    ((g .cooperatie).vermeldingen {}).contains .goodwill = true := by decide

/-- **Vergeet het voorstel één vereist punt, dan is het niet volledig.** Ook één bestuur dat niet meedeed of één ontbrekende ondertekening is een fout. -/
theorem art2_312_voorstel (m : Fusievermelding) (h : m ∈ fusieVoorbeeld.vermeldingen {}) : let f := fusieVoorbeeld; let alle := f.vermeldingen {}; let t : Titel7Ondertekening := ⟨[.gezet], none⟩
    f.voorstelInOrde {} [1, 2] alle [t, t] = true ∧ f.voorstelInOrde {} [1, 2] (alle.filter (· != m)) [t, t] = false ∧ f.voorstelInOrde {} [1] alle [t, t] = false ∧
    f.voorstelInOrde {} [1, 2] alle [t] = false ∧ f.voorstelInOrde {} [1, 2] alle [t, ⟨[.ontbreekt false], none⟩] = false := by
  have h' : m ∈ [Fusievermelding.rechtsvormNaamEnZetel 1, .rechtsvormNaamEnZetel 2, .statutenNu, .statutenNaFusie, .bestuurNaFusie, .cijfersVanaf 2, .maatregelenLidmaatschap, .werkzaamheden, .goodwill, .uitkeerbareReserves] := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## De toelichting (art. 2:313 lid 1, 3 en 4) -/

/-- Art. 2:313 lid 4 en 2:315 lid 3: "de leden of aandeelhouders van de fuserende rechtspersonen" stemmen in: allemaal. -/
@[artikel "2:313" 4, artikel "2:315" 3]
def fusieAllenStemmenIn (instemming : List Bool) : Bool := !instemming.isEmpty && instemming.all id

/-- Art. 2:313 lid 1, 3 en 4: het bestuur van partij `p` moet een toelichting geven. Niet voor een verdwijnende partij "In de gevallen van de artikelen 310 lid 4 en
333", "tenzij anderen dan de verkrijgende rechtspersoon een bijzonder recht" tegenover haar hebben (`bijzonderGerechtigden`), en niet als allen instemmen. -/
@[artikel "2:313" 1, artikel "2:313" 3, artikel "2:313" 4]
def art2_313_toelichtingNodig (f : Fusie) (p : Fusiepartij) (u : FusieBijzondereUitkomst) (bijzonderGerechtigden : List Nat) (instemming : List Bool) : Bool :=
  !fusieAllenStemmenIn instemming &&
    !(f.verdwijnend.contains p && (f.viaLid4 p || u.geval333) && bijzonderGerechtigden.all (· == f.verkrijger.nummer))

/-- **Slokt een stichting haar eigen bv op, dan legt de bv niets uit en de stichting wel.** Heeft iemand anders een winstrecht in die bv, dan moet de bv het toch
uitleggen. Eén aandeelhouder die niet instemt, houdt de toelichting verplicht; twee stichtingen zonder leden moeten haar altijd geven. -/
theorem art2_313_lid3_4_uitleg : let st : Fusiepartij := { nummer := 1, vorm := .stichting }; let bv : Fusiepartij := { nummer := 2, vorm := .beslotenVennootschap, houders := [1] }
    let s : Fusie := { partijen := [st, bv], verkrijger := .partij 1 }; let f := fusieVoorbeeld; let p : Fusiepartij := { nummer := 2, vorm := .beslotenVennootschap, houders := [9] }
    let q : Fusiepartij := { nummer := 1, vorm := .beslotenVennootschap, houders := [8] }
    art2_313_toelichtingNodig s bv {} [] [] = false ∧ art2_313_toelichtingNodig s st {} [] [] = true ∧ art2_313_toelichtingNodig s bv {} [1] [] = false ∧ art2_313_toelichtingNodig s bv {} [1, 5] [] = true ∧
    art2_313_toelichtingNodig f p {} [] [] = true ∧ art2_313_toelichtingNodig f p { geval333 := true } [] [] = false ∧ art2_313_toelichtingNodig f q { geval333 := true } [] [] = true ∧
    art2_313_toelichtingNodig f p {} [] [true, true] = false ∧ art2_313_toelichtingNodig f p {} [] [true, false] = true := by decide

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

/-- Art. 2:320 lid 1: "Hij die, anders dan als lid of aandeelhouder, een bijzonder recht jegens een verdwijnende rechtspersoon heeft", krijgt "een gelijkwaardig recht in de
verkrijgende rechtspersoon … of schadeloosstelling". Uitkomst: wat daarmee in de plaats komt; `none`: het aanbod voldoet niet. -/
@[artikel "2:320" 1]
def Fusieaanbod.inDePlaats : Fusieaanbod → Option FusieInDePlaats
  | .recht true => some .bijzonderRecht
  | .schadeloosstelling b => some (.geld b)
  | .recht false | .niets => none

/-- Art. 2:320 lid 1: deze verkrijger moet de houder van een bijzonder recht jegens `n` een aanbod doen. -/
@[artikel "2:320" 1]
def art2_320_lid1_geldt (f : Fusie) (n : Nat) (alsLidOfAandeelhouder : Bool) : Bool := f.verdwijnend.any (·.nummer == n) && !alsLidOfAandeelhouder

/-- De deskundigen die de schadeloosstelling bepalen. -/
@[artikel "2:320" 2]
structure Fusiedeskundigen where
  /-- "een of meer onafhankelijke deskundigen": per deskundige of hij onafhankelijk is. -/
  onafhankelijk : List Bool := [true]
  /-- "ten verzoeke van de meest gerede partij". -/
  opVerzoekVanPartij : Bool := true
  /-- "door de voorzieningenrechter van de rechtbank van het arrondissement waarin de woonplaats van de verkrijgende rechtspersoon is gelegen". -/
  doorVoorzieningenrechter : Bool := true
  arrondissementVerkrijger : Bool := true
  bedrag : Nat
  deriving DecidableEq, Repr

/-- Art. 2:320 lid 2: de hoogte van de schadeloosstelling: wat partijen afspreken, en "bij gebreke van overeenstemming" wat de deskundigen bepalen. -/
@[artikel "2:320" 2]
def art2_320_lid2_bedrag (overeengekomen : Option Nat) (d : Option Fusiedeskundigen) : Option Nat :=
  overeengekomen.or ((d.filter fun d => !d.onafhankelijk.isEmpty && d.onafhankelijk.all id && d.opVerzoekVanPartij && d.doorVoorzieningenrechter && d.arrondissementVerkrijger).map (·.bedrag))

/-- **Had de bank pandrecht op aandelen in de verdwenen bv, dan heeft zij dat nu op de nieuwe aandelen en het geld.** Krijgt de aandeelhouder niets, dan moet de
verkrijger de bank iets gelijkwaardigs geven. Een pandrecht op aandelen in de verkrijger verandert niet. -/
theorem art2_319_bank : let f := fusieVoorbeeld; let na (b : Fusiebelang) (geld : Nat) := ((f.opvolging b).inDePlaats geld).map art2_319_beperktRecht
    na { inRechtspersoon := 2, aandelen := some (3, 1, 1) } 0 = some (.gaatOverOp [.lidmaatschapOfAandelen 1]) ∧ na { inRechtspersoon := 2, aandelen := some (3, 1, 1) } 50 = some (.gaatOverOp [.lidmaatschapOfAandelen 1, .geld 50]) ∧
    na { inRechtspersoon := 2, aandelen := some (1, 1, 3) } 0 = some .gelijkwaardigeVervanging ∧ na { inRechtspersoon := 2, aandelen := some (1, 1, 3) } 20 = some (.gaatOverOp [.geld 20]) ∧
    na { inRechtspersoon := 1 } 0 = none := by decide

/-- **Wie een recht op een deel van de winst van de verdwenen bv had, krijgt een even goed recht of geld.** Over het bedrag beslissen zij samen, en anders onafhankelijke
deskundigen die de voorzieningenrechter benoemt. Een pandrecht op dat winstrecht gaat mee. Wie alleen aandeelhouder is, heeft hier niets aan. -/
theorem art2_320_winstrecht (b : Nat) : let f := fusieVoorbeeld; let d : Fusiedeskundigen := { bedrag := 800 }
    art2_320_lid1_geldt f 2 false = true ∧ art2_320_lid1_geldt f 2 true = false ∧ art2_320_lid1_geldt f 1 false = false ∧
    (Fusieaanbod.recht true).inDePlaats = some .bijzonderRecht ∧ (Fusieaanbod.recht false).inDePlaats = none ∧ (Fusieaanbod.schadeloosstelling b).inDePlaats = some (.geld b) ∧ Fusieaanbod.niets.inDePlaats = none ∧
    (Fusieaanbod.schadeloosstelling b).inDePlaats.map (fun x => art2_319_beperktRecht [x]) = some (.gaatOverOp [.geld b]) ∧
    art2_320_lid2_bedrag (some b) (some d) = some b ∧ art2_320_lid2_bedrag none (some d) = some 800 ∧ art2_320_lid2_bedrag none none = none ∧
    art2_320_lid2_bedrag none (some { d with onafhankelijk := [] }) = none ∧ art2_320_lid2_bedrag none (some { d with onafhankelijk := [true, false] }) = none ∧
    art2_320_lid2_bedrag none (some { d with opVerzoekVanPartij := false }) = none ∧ art2_320_lid2_bedrag none (some { d with doorVoorzieningenrechter := false }) = none ∧
    art2_320_lid2_bedrag none (some { d with arrondissementVerkrijger := false }) = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
