import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Aandelenoverdracht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvVergadering

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 4: stemmen, besluiten en statuten wijzigen (art. 2:117–2:128)

Bron: BWBR0003045, toestand 1 januari 2027.
<https://wetten.overheid.nl/BWBR0003045/2027-01-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Naar de vergadering (art. 2:117–2:117c en 2:119) -/

/-- Wie voor een aandeelhouder of certificaathouder optreedt. -/
@[artikel "2:117" 1]
inductive Gemachtigde where
  /-- Advocaat, (toegevoegd of kandidaat-)notaris, registeraccountant of accountant-administratieconsulent. -/
  | beroepsbeoefenaar
  | ander
  deriving DecidableEq, Repr

/-- Art. 2:117 lid 1, 2, 6 en 7: hij mag met zijn volmacht namens de houder komen. De volmacht is schriftelijk of elektronisch vastgelegd; de statuten kunnen vertegenwoordiging beperken, maar niet door de beroepsbeoefenaars en niet bij een
beursvennootschap. -/
@[artikel "2:117" 1, artikel "2:117" 2, artikel "2:117" 6, artikel "2:117" 7]
def Gemachtigde.toegelaten (g : Gemachtigde) (schriftelijkOfElektronisch statutenSluitenUit : Bool) (n : Notering) : Bool := schriftelijkOfElektronisch && (!statutenSluitenUit || g == .beroepsbeoefenaar || n.beurs)

/-- Wie iets in de vergadering wil doen. -/
@[artikel "2:117" 1, artikel "2:117" 2, artikel "2:117" 4, artikel "2:117" 5]
inductive Aanwezige where
  | aandeelhouder
  /-- Houder van een certificaat dat met medewerking van de nv is uitgegeven. -/
  | certificaathouder
  | bestuurderOfCommissaris
  /-- De accountant van art. 2:393; `overJaarrekening`: de vergadering besluit over de vaststelling van de jaarrekening. -/
  | accountant (overJaarrekening : Bool)
  | buitenstaander
  deriving DecidableEq, Repr

/-- Wat iemand in de vergadering mag. -/
@[artikel "2:117" 1, artikel "2:117" 2, artikel "2:117" 4, artikel "2:117" 5]
structure Zaalrecht where
  bijwonen : Bool
  spreken : Bool
  stemmen : Bool
  /-- "als zodanig … een raadgevende stem". -/
  adviseren : Bool
  deriving DecidableEq, Repr

/-- Art. 2:117 lid 1–5: de rechten in de vergadering. `inGebreke`: de statuten sluiten wie in gebreke is een verplichting na te komen van deelname uit, en dat is hij. -/
@[artikel "2:117" 1, artikel "2:117" 2, artikel "2:117" 3, artikel "2:117" 4, artikel "2:117" 5]
def Aanwezige.recht (a : Aanwezige) (inGebreke : Bool) : Zaalrecht := match a with
  | .aandeelhouder => if inGebreke then ⟨false, false, false, false⟩ else ⟨true, true, true, false⟩
  | .certificaathouder => if inGebreke then ⟨false, false, false, false⟩ else ⟨true, true, false, false⟩
  | .bestuurderOfCommissaris => ⟨true, true, false, true⟩
  | .accountant over => ⟨over, over, false, false⟩
  | .buitenstaander => ⟨false, false, false, false⟩

/-- Art. 2:117 lid 1, tweede zin: houders van onderaandelen, "tezamen uitmakende het bedrag van een aandeel, oefenen deze rechten gezamenlijk uit, hetzij door één van
hen, hetzij door een schriftelijk gevolmachtigde". `optredenden`: hoeveel personen dat voor hen doen. -/
@[artikel "2:117" 1]
def art2_117_onderaandelen (v : Aandelenverdeling) (onderaandelen optredenden : Nat) : Bool := decide (0 < v.heleAandelen onderaandelen ∧ optredenden = 1)

/-- **Tien houders van een tiende aandeel sturen één van hen.** Met negen tienden komt er niemand, en met z'n tienen het woord voeren kan niet. -/
theorem art2_117_tiende : let v : Aandelenverdeling := ⟨4500, 1000, 10⟩
    art2_117_onderaandelen v 10 1 = true ∧ art2_117_onderaandelen v 9 1 = false ∧ art2_117_onderaandelen v 10 10 = false ∧ art2_117_onderaandelen v 10 0 = false := by decide

/-- **Een certificaathouder mag alles zeggen maar niet stemmen, en je advocaat mag er altijd bij.** De accountant komt alleen voor de jaarrekening. -/
theorem art2_117_zaal : (Aanwezige.certificaathouder.recht false) = ⟨true, true, false, false⟩ ∧ (Aanwezige.aandeelhouder.recht false) = ⟨true, true, true, false⟩ ∧ (Aanwezige.aandeelhouder.recht true).bijwonen = false ∧
    (Aanwezige.certificaathouder.recht true).spreken = false ∧ (Aanwezige.bestuurderOfCommissaris.recht true) = ⟨true, true, false, true⟩ ∧ ((Aanwezige.accountant false).recht false).bijwonen = false ∧ ((Aanwezige.accountant true).recht false).spreken = true ∧
    ((Aanwezige.accountant true).recht false).stemmen = false ∧ (Aanwezige.buitenstaander.recht false).bijwonen = false ∧
    Gemachtigde.beroepsbeoefenaar.toegelaten true true .geen = true ∧ Gemachtigde.ander.toegelaten true true .geen = false ∧ Gemachtigde.ander.toegelaten true true .gereglementeerdeMarkt = true ∧ Gemachtigde.ander.toegelaten true false .geen = true ∧
    Gemachtigde.beroepsbeoefenaar.toegelaten false false .geen = false := by decide

/-- Art. 2:117 lid 3: het voorschrift om bewijsstukken "vóór de algemene vergadering in bewaring" te geven, geldt: het staat in de statuten, de oproeping noemt plaats en
dag, die dag is niet vroeger dan de zevende dag voor de vergadering en niet later dan de vergadering, en het is geen beursvennootschap. -/
@[artikel "2:117" 3]
def art2_117_lid3_inbewaring (inStatuten plaatsEnDagInOproeping : Bool) (uiterlijk vergadering : Dag) (n : Notering) : Bool :=
  inStatuten && plaatsEnDagInOproeping && !n.beurs && decide (vergadering ≤ uiterlijk + 7 ∧ uiterlijk ≤ vergadering)

/-- Art. 2:117 lid 3, tweede en vierde zin: geldt het voorschrift, dan moet wie wil komen zijn bewijsstukken op tijd hebben ingeleverd. Dat geldt "mede voor de houders van
de certificaten", maar niet voor wie op een andere grond komt. -/
@[artikel "2:117" 3]
def Aanwezige.bewijsInOrde (a : Aanwezige) (voorschriftGeldt : Bool) (uiterlijk : Dag) (ingeleverd : Option Dag) : Bool :=
  !voorschriftGeldt || !(a == .aandeelhouder || a == .certificaathouder) || ingeleverd.any (· ≤ uiterlijk)

/-- **Je aandeelbewijs moet vóór de vergadering binnen zijn, niet erna**, ook als je certificaten hebt. Een commissaris hoeft niets in te leveren. -/
theorem art2_117_lid3_bewijs : art2_117_lid3_inbewaring true true 101 100 .geen = false ∧ art2_117_lid3_inbewaring true true 100 100 .geen = true ∧
    art2_117_lid3_inbewaring true false 95 100 .geen = false ∧ Aanwezige.aandeelhouder.bewijsInOrde true 95 (some 95) = true ∧
    Aanwezige.certificaathouder.bewijsInOrde true 95 (some 96) = false ∧ Aanwezige.certificaathouder.bewijsInOrde true 95 none = false ∧
    Aanwezige.aandeelhouder.bewijsInOrde false 95 none = true ∧ Aanwezige.bestuurderOfCommissaris.bewijsInOrde true 95 none = true := by decide

/-- Art. 2:117 lid 6: een beursvennootschap moet de volmacht ook elektronisch kunnen ontvangen. -/
@[artikel "2:117" 6]
def volmachtElektronischTeMelden (n : Notering) : Bool := n.beurs

/-- Een voorwaarde aan het gebruik van het elektronische communicatiemiddel. -/
@[artikel "2:117a" 3, artikel "2:117aa" 5]
structure Toegangsvoorwaarde where
  /-- Redelijk en nodig voor identificatie, betrouwbaarheid en veiligheid. -/
  redelijkEnNoodzakelijk : Bool
  /-- In de statuten zelf; anders krachtens de statuten. -/
  inStatutenZelf : Bool := true
  inOproeping : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:117a lid 3 en 2:117aa lid 5: de voorwaarde geldt. Staat zij niet in de statuten zelf, of is art. 2:114 lid 1 onder d van toepassing (`Notering.beurs`), dan moet de oproeping haar noemen. -/
@[artikel "2:117a" 3, artikel "2:117aa" 5]
def Toegangsvoorwaarde.geldt (t : Toegangsvoorwaarde) (n : Notering) : Bool := t.redelijkEnNoodzakelijk && ((t.inStatutenZelf && !n.beurs) || t.inOproeping)

/-- Art. 2:117a lid 1–3 en 2:117aa lid 2–5: iemand kan op afstand meedoen aan een vergadering van een nv: de toegang is in orde, en hij voldoet aan elke voorwaarde die geldt (`voorwaarden`: met of hij eraan voldoet). -/
@[artikel "2:117a" 1, artikel "2:117a" 2, artikel "2:117a" 3, artikel "2:117aa" 2, artikel "2:117aa" 4, artikel "2:117aa" 5]
def art2_117a_kanMeedoen (t : Toegangsregeling) (n : Notering) (overJaarrekening : Bool) (v : Toegangsvorm) (m : Vergadermiddel) (metStemrecht : Bool) (voorwaarden : List (Toegangsvoorwaarde × Bool)) : Bool :=
  t.opAfstand n overJaarrekening v m metStemrecht && voorwaarden.all fun (w, voldaan) => voldaan || !w.geldt n

/-- **Een eis die in de oproeping ontbreekt, houdt op de beurs niemand buiten, ook als hij in de statuten staat.** Buiten de beurs wel. -/
theorem art2_117a_eisVergeten : let t : Toegangsregeling := { statuten := [.hybride] }; let eis : Toegangsvoorwaarde := ⟨true, true, false⟩; let f (n : Notering) (v : Bool) := art2_117a_kanMeedoen t n false .hybride {} true [(eis, v)]
    f .geen false = false ∧ f .geen true = true ∧ f .gereglementeerdeMarkt false = true ∧ art2_117a_kanMeedoen {} .geen false .hybride {} true [] = false := by decide

/-- **Een onverwachte technische eis moet in de oproeping staan, op de beurs ook als zij al in de statuten stond.** Een eis die niet nodig is voor identificatie of veiligheid, geldt nooit. Een volmacht kan op
de beurs altijd elektronisch worden gemeld. -/
theorem art2_117a_voorwaarden : Toegangsvoorwaarde.geldt ⟨true, false, false⟩ .geen = false ∧ Toegangsvoorwaarde.geldt ⟨true, false, true⟩ .geen = true ∧
    Toegangsvoorwaarde.geldt ⟨true, true, false⟩ .geen = true ∧ Toegangsvoorwaarde.geldt ⟨true, true, false⟩ .gereglementeerdeMarkt = false ∧ Toegangsvoorwaarde.geldt ⟨true, true, true⟩ .gereglementeerdeMarkt = true ∧ Toegangsvoorwaarde.geldt ⟨false, true, true⟩ .geen = false ∧
    volmachtElektronischTeMelden .gereglementeerdeMarkt = true ∧ volmachtElektronischTeMelden .multilateraleHandelsfaciliteit = false ∧ art2_117_lid3_inbewaring true true 93 100 .geen = true ∧ art2_117_lid3_inbewaring true true 92 100 .geen = false ∧
    art2_117_lid3_inbewaring true true 93 100 .gereglementeerdeMarkt = false ∧ art2_117_lid3_inbewaring false true 93 100 .geen = false := by decide

/-- **Art. 2:117a lid 3 noemt de beursoproeping van art. 2:114 lid 1 onder d, maar geldt voor geen enkele vennootschap die haar moet doen**: lid 6 zondert die allemaal uit, en voor hen geldt art. 2:117aa lid 5.
In New York genoteerde vennootschappen vallen ook onder art. 2:117aa, maar hoeven een eis uit de statuten niet in de oproeping te herhalen. -/
theorem art2_117a_lid3_dodeVerwijzing (n : Notering) : (n.digitaleBeurskring = false → n.beurs = false) ∧ Toegangsvoorwaarde.geldt ⟨true, true, false⟩ .vergelijkbaarBuitenEU = true := by cases n <;> decide

/-- Art. 2:117b lid 3 en 5 en 2:119 lid 2 en 4: de dag van registratie: de achtentwintigste dag voor de vergadering, of bij een noodemissie van een bank (art. 2:115 lid 3) de dag uit de statuten. -/
@[artikel "2:117b" 3, artikel "2:117b" 5, artikel "2:119" 2, artikel "2:119" 4]
def registratiedag (vergadering : Dag) (nood : Option (Noodemissie × Dag)) : Dag := (nood.filter (·.1.geldt)).elim (vergadering - 28) (·.2)

/-- Een aandeelhouder of certificaathouder rond de registratiedag. -/
@[artikel "2:117b" 2, artikel "2:119" 1, artikel "2:119" 4]
structure Aandelenperiode where
  gekregen : Dag
  verkocht : Option Dag := none
  /-- Ingeschreven in het register dat het bestuur aanwees. -/
  ingeschreven : Bool := true
  deriving DecidableEq, Repr

/-- Hij had op deze dag de aandelen. -/
def Aandelenperiode.hadOp (a : Aandelenperiode) (d : Dag) : Bool := decide (a.gekregen ≤ d) && a.verkocht.all (d < ·)

/-- Art. 2:117b lid 2 en 2:119 lid 1: hij telt op deze registratiedag: "die op de … dag van registratie die rechten hebben en als zodanig zijn ingeschreven". -/
@[artikel "2:117b" 2, artikel "2:119" 1, artikel "2:119" 4]
def Aandelenperiode.geregistreerdOp (a : Aandelenperiode) (dag : Dag) : Bool := a.hadOp dag && a.ingeschreven

/-- Waarom met een registratiedag wordt gewerkt (art. 2:119 lid 1 en 4). `bepaald`: het bestuur heeft bij de bijeenroeping bepaald dat de registratiedag geldt; de machtiging
geeft het alleen die bevoegdheid. -/
@[artikel "2:119" 1, artikel "2:119" 4]
inductive Registratiegrond where
  /-- Een machtiging van de algemene vergadering aan het bestuur, van en tot en met deze dagen. -/
  | machtiging (van tot : Dag) (bepaald : Bool)
  /-- Een machtiging in de statuten, voor onbepaalde tijd. -/
  | statuten (bepaald : Bool)
  /-- Lid 4: opgeroepen onder een statutaire bepaling van art. 2:115 lid 3, met de registratiedag uit de statuten. Zij gaat voor op de andere gronden. -/
  | noodemissie (nood : Noodemissie) (dag : Dag)
  deriving DecidableEq, Repr

/-- Art. 2:119 lid 1 en 4: de grond is toereikend voor een vergadering die op deze dag bijeen wordt geroepen. Een machtiging geldt "voor een periode van ten hoogste vijf
jaren", en de bijeenroeping valt in die periode. Is zij voor langer gegeven, dan geldt zij de eerste vijf jaar (lezing; anders gelezen is zij helemaal ongeldig). -/
@[artikel "2:119" 1, artikel "2:119" 4]
def Registratiegrond.toereikend (g : Registratiegrond) (bijeengeroepen : Dag) : Bool := match g with
  | .machtiging van tot bepaald => bepaald && decide (van ≤ bijeengeroepen ∧ bijeengeroepen ≤ min tot (Kalender.jarenLater van 5))
  | .statuten bepaald => bepaald
  | .noodemissie nood _ => nood.geldt

/-- Art. 2:119 lid 2 en 4: de registratiedag die bij deze grond hoort. -/
@[artikel "2:119" 2, artikel "2:119" 4]
def Registratiegrond.dag (g : Registratiegrond) (vergadering : Dag) : Dag := match g with
  | .noodemissie nood d => registratiedag vergadering (some (nood, d))
  | _ => registratiedag vergadering none

/-- Art. 2:119 lid 1 en 4: hij is stem- of vergadergerechtigd: met een registratiedag telt wie de aandelen of certificaten toen had en was ingeschreven, zonder registratiedag
wie ze bij de vergadering heeft. Bij een beursvennootschap geldt de achtentwintigste dag ook zonder toereikende grond (lid 1, derde zin). Het gaat om de rechten van art. 2:117 lid 1 en 2, in de zaal of op
afstand (art. 2:117a lid 1 en 4, en voor de beurs art. 2:117aa lid 2 en 6; zie `Verwijzingen.lean`). -/
@[artikel "2:119" 1, artikel "2:119" 4]
def Aandelenperiode.magStemmen (a : Aandelenperiode) (bijeengeroepen vergadering : Dag) (n : Notering) (g : Option Registratiegrond) : Bool :=
  match g.filter (·.toereikend bijeengeroepen) with
  | some g => a.geregistreerdOp (g.dag vergadering)
  | none => if n.beurs then a.geregistreerdOp (registratiedag vergadering none) else a.hadOp vergadering

/-- **Wie zijn aandelen een week voor de vergadering verkocht, stemt nog mee, en de koper niet**, als er een registratiedag geldt. Dat is de prijs van een vaste peildag. -/
theorem art2_119_verkoper : let v := Datum.nr ⟨2026, 9, 30⟩; let o := v - 42
    let verkoper : Aandelenperiode := { gekregen := 0, verkocht := some (v - 7) }; let koper : Aandelenperiode := { gekregen := v - 7 }
    verkoper.magStemmen o v .gereglementeerdeMarkt none = true ∧ koper.magStemmen o v .gereglementeerdeMarkt none = false ∧ verkoper.magStemmen o v .geen none = false ∧ koper.magStemmen o v .geen none = true ∧
    ({ verkoper with ingeschreven := false } : Aandelenperiode).magStemmen o v .gereglementeerdeMarkt none = false ∧
    verkoper.magStemmen o v .geen (some (.statuten true)) = true ∧ ({ gekregen := v - 28 } : Aandelenperiode).magStemmen o v .gereglementeerdeMarkt none = true ∧
    ({ gekregen := v - 27 } : Aandelenperiode).magStemmen o v .gereglementeerdeMarkt none = false ∧
    ({ gekregen := 0, verkocht := some (v - 28) } : Aandelenperiode).magStemmen o v .gereglementeerdeMarkt none = false ∧ registratiedag v (some ({}, v - 4)) = v - 4 ∧
    registratiedag v (some ({ noodzakelijk := false }, v - 4)) = v - 28 := by decide +kernel

/-- **Een machtiging uit 2020 is in 2026 op**, en een bestuur dat de registratiedag niet bepaalt, heeft er geen. Een machtiging voor acht jaar geldt de eerste vijf. -/
theorem art2_119_machtiging : let v := Datum.nr ⟨2026, 9, 30⟩; let o := v - 20; let a : Aandelenperiode := { gekregen := 0, verkocht := some (v - 7) }
    let m (van tot : Nat) (bepaald : Bool) := some (Registratiegrond.machtiging (Datum.nr ⟨van, 6, 1⟩) (Datum.nr ⟨tot, 6, 1⟩) bepaald)
    a.magStemmen o v .geen (m 2022 2027 true) = true ∧ a.magStemmen o v .geen (m 2020 2025 true) = false ∧ a.magStemmen o v .geen (m 2021 2027 true) = false ∧ a.magStemmen o v .geen (m 2022 2030 true) = true ∧
    a.magStemmen o v .geen (m 2022 2027 false) = false ∧ a.magStemmen o v .geen (some (.statuten false)) = false := by decide +kernel

/-- **Een machtiging werkt van de eerste tot en met de laatste dag**, en een te lange tot en met de dag vijf jaar later. -/
theorem art2_119_machtigingGrens : let d (j m dag : Nat) := Datum.nr ⟨j, m, dag⟩; let g := Registratiegrond.machtiging (d 2022 6 1) (d 2024 6 1) true
    let lang := Registratiegrond.machtiging (d 2022 6 1) (d 2030 6 1) true
    g.toereikend (d 2022 6 1) = true ∧ g.toereikend (d 2022 5 31) = false ∧ g.toereikend (d 2024 6 1) = true ∧ g.toereikend (d 2024 6 2) = false ∧
    lang.toereikend (d 2027 6 1) = true ∧ lang.toereikend (d 2027 6 2) = false := by decide +kernel

/-- **Bij een noodemissie telt de registratiedag uit de statuten**, ook voor wie zijn aandelen binnen de gewone 28 dagen kreeg. Is het geen echte noodemissie, dan niet. -/
theorem art2_119_noodemissie : let v := Datum.nr ⟨2026, 9, 30⟩; let a : Aandelenperiode := { gekregen := v - 5, verkocht := some (v - 2) }
    a.magStemmen (v - 10) v .geen (some (.noodemissie {} (v - 4))) = true ∧ a.magStemmen (v - 10) v .gereglementeerdeMarkt none = false ∧
    a.magStemmen (v - 10) v .geen (some (.noodemissie {} (v - 6))) = false ∧ a.magStemmen (v - 10) v .geen (some (.noodemissie { noodzakelijk := false } (v - 4))) = false := by decide +kernel

/-- **Bij een beursfonds stemt de koper van vijf dagen voor de vergadering nooit**, ook niet als het bestuur zich op een verlopen machtiging of een onechte noodemissie beroept:
dan geldt de gewone registratiedag, niet de dag van de vergadering. Buiten de beurs stemt hij dan wel. -/
theorem art2_119_beursTerugval : let v := Datum.nr ⟨2026, 9, 30⟩; let koper : Aandelenperiode := { gekregen := v - 5 }; let oud : Aandelenperiode := { gekregen := 0, verkocht := some (v - 5) }
    let m := some (Registratiegrond.machtiging (Datum.nr ⟨2020, 6, 1⟩) (Datum.nr ⟨2025, 6, 1⟩) true); let nood := some (Registratiegrond.noodemissie { noodzakelijk := false } (v - 4))
    let b := Notering.gereglementeerdeMarkt
    [none, m, nood, some (.statuten false)].all (fun g => !koper.magStemmen (v - 42) v b g && oud.magStemmen (v - 42) v b g) = true ∧
    [none, m, nood, some (.statuten false)].all (fun g => koper.magStemmen (v - 42) v .geen g && !oud.magStemmen (v - 42) v .geen g) = true ∧
    koper.magStemmen (v - 10) v b (some (.noodemissie {} (v - 4))) = true := by decide +kernel

/-- Art. 2:117b lid 1 en 5: een stem vooraf, per brief of elektronisch, telt mee: de statuten staan het toe en zij is niet vóór de dag van registratie uitgebracht. -/
@[artikel "2:117b" 1, artikel "2:117b" 5]
def art2_117b_telt (inStatuten : Bool) (uitgebracht vergadering : Dag) (nood : Option (Noodemissie × Dag)) : Bool := inStatuten && decide (registratiedag vergadering nood ≤ uitgebracht ∧ uitgebracht ≤ vergadering)

/-- Art. 2:117b lid 1, 2 en 5: de stem vooraf van deze houder telt: wie op de registratiedag de rechten had en was ingeschreven, "ongeacht wie ten tijde van de algemene
vergadering de rechthebbenden op de aandelen zijn". Een machtiging als in art. 2:119 is daarvoor niet nodig. -/
@[artikel "2:117b" 1, artikel "2:117b" 2, artikel "2:117b" 5]
def Aandelenperiode.stemVoorafTelt (a : Aandelenperiode) (inStatuten : Bool) (uitgebracht vergadering : Dag) (nood : Option (Noodemissie × Dag)) : Bool :=
  art2_117b_telt inStatuten uitgebracht vergadering nood && a.geregistreerdOp (registratiedag vergadering nood)

/-- **Wie per brief stemde en daarna verkocht, heeft gestemd**, ook in een nv die verder geen registratiedag kent. De koper kan niet vooraf stemmen. -/
theorem art2_117b_verkocht : let v := Datum.nr ⟨2026, 9, 30⟩; let a : Aandelenperiode := { gekregen := 0, verkocht := some (v - 7) }
    a.stemVoorafTelt true (v - 20) v none = true ∧ a.magStemmen (v - 30) v .geen none = false ∧ ({ gekregen := v - 7 } : Aandelenperiode).stemVoorafTelt true (v - 6) v none = false ∧
    ({ a with ingeschreven := false } : Aandelenperiode).stemVoorafTelt true (v - 20) v none = false ∧ a.stemVoorafTelt true (v - 29) v none = false ∧
    ({ gekregen := v - 5 } : Aandelenperiode).stemVoorafTelt true (v - 3) v (some ({}, v - 4)) = true ∧
    ({ gekregen := v - 5 } : Aandelenperiode).stemVoorafTelt true (v - 3) v (some ({ besluitTotUitgifte := false }, v - 4)) = false := by decide +kernel

/-- Art. 2:117b lid 4 en 2:119 lid 3: de oproeping noemt de registratiedag, hoe men zich laat registreren en hoe men zijn rechten uitoefent. -/
@[artikel "2:117b" 4, artikel "2:119" 3]
def registratieInOproeping (dag wijzeRegistreren wijzeUitoefenen : Bool) : Bool := dag && wijzeRegistreren && wijzeUitoefenen

/-- Art. 2:117c en 2:120 lid 6: wat een stemmer terug hoort: een ontvangstbevestiging van een elektronische stem, en bij een beursvennootschap na afloop een bevestiging dat
zijn stem is geteld, op verzoek van "de aandeelhouder of een door die aandeelhouder aangewezen derde" (`bevoegd`) en als hij dat nog niet weet. Het verzoek komt "uiterlijk
drie maanden na afloop van de vergadering"; vóór de vergadering mag ook. -/
@[artikel "2:117c", artikel "2:120" 6]
def stembevestiging (elektronischGestemd : Bool) (n : Notering) (vergadering : Dag) (verzoek : Option Dag) (bevoegd alBekend : Bool) : Bool × Bool :=
  (elektronischGestemd, n.beurs && bevoegd && !alBekend && verzoek.any fun d => binnenTermijn vergadering (.maanden 3) (some (max d vergadering)))

/-- **Te vroeg stemmen is niet stemmen**: een brief van een maand voor de vergadering telt niet, een van vier weken wel. Bij een vereniging kan een elektronische stem al dertig dagen vooraf (art. 2:38 lid 8); een brief noemt dat lid niet. -/
theorem art2_117b_brief : let v := Datum.nr ⟨2026, 9, 30⟩
    art2_117b_telt true (v - 28) v none = true ∧ art2_117b_telt true (v - 29) v none = false ∧ art2_38_voorafStem true [] 29 = true ∧ art2_38_voorafStem true [] 31 = false ∧ art2_117b_telt false (v - 5) v none = false ∧ art2_117b_telt true (v + 1) v none = false ∧ art2_117b_telt true v v none = true ∧
    art2_117b_telt true (v - 5) v (some ({}, v - 4)) = false ∧ art2_117b_telt true (v - 5) v (some ({ noodzakelijk := false }, v - 4)) = true ∧ registratieInOproeping true true false = false ∧ registratieInOproeping true false true = false ∧ registratieInOproeping false true true = false ∧ registratieInOproeping true true true = true ∧
    stembevestiging true .gereglementeerdeMarkt v (some (Datum.nr ⟨2026, 12, 30⟩)) true false = (true, true) ∧ stembevestiging false .gereglementeerdeMarkt v (some (Datum.nr ⟨2026, 12, 31⟩)) true false = (false, false) ∧
    (stembevestiging true .gereglementeerdeMarkt v (some (v - 1)) true false).2 = true ∧ (stembevestiging true .gereglementeerdeMarkt v (some v) false false).2 = false ∧ (stembevestiging true .gereglementeerdeMarkt v none true false).2 = false ∧
    (stembevestiging true .gereglementeerdeMarkt v (some v) true true).2 = false ∧ (stembevestiging true .geen v (some v) true false).2 = false := by decide +kernel

/-! ## Hoeveel stemmen (art. 2:118) -/

/-- Een aandeelhouder met zijn aandelen, als lijst van nominale bedragen. -/
@[artikel "2:118" 2, artikel "2:118" 3, artikel "2:118" 7]
structure Stemmer where
  aandelen : List Nat
  /-- Hij is de vennootschap of een dochter, als aandeelhouder, vruchtgebruiker of pandhouder. -/
  vennootschapOfDochter : Bool := false
  /-- Het bedrag van zijn aandelen "waarvan een hunner de certificaten houdt": voor die aandelen kan hij niet stemmen, voor de andere wel. -/
  certificatenBijVennootschap : Nat := 0
  /-- Hij is in gebreke met een wettelijke of statutaire verplichting en de statuten ontzeggen hem daarom de stem. -/
  inGebreke : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:118 lid 1–3 en 7: het aantal stemmen: zo vaak als het kleinste aandeel in zijn gezamenlijke bedrag past, naar beneden afgerond. Bij gelijke aandelen is dat het aantal aandelen. -/
@[artikel "2:118" 1, artikel "2:118" 2, artikel "2:118" 3, artikel "2:118" 7]
def Stemmer.stemmen (s : Stemmer) (kleinsteAandeel : Nat) : Nat := 
  if s.vennootschapOfDochter || s.inGebreke then 0 else (s.aandelen.sum - s.certificatenBijVennootschap) / kleinsteAandeel

/-- Een andere stemregeling in de statuten (art. 2:118 lid 4 en 5). -/
@[artikel "2:118" 4, artikel "2:118" 5]
inductive Stemregeling where
  /-- Lid 4: een plafond. `stemmenBijBedrag`: het aantal stemmen bij oplopende bedragen, als paren van gewone stemmen en toegekende stemmen. -/
  | plafond (stemmenBijBedrag : List (Nat × Nat))
  /-- Lid 5: een andere verdeling: het aantal stemmen van elke aandeelhouder. -/
  | anders (stemmenPerHouder : List Nat)
  deriving DecidableEq, Repr

/-- Art. 2:118 lid 1, 4 en 5: de regeling mag. Bij een plafond krijgen gelijke bedragen gelijke stemmen en is de regeling voor een groter bedrag "niet gunstiger" dan voor een kleiner: verhoudingsgewijs nooit
meer stemmen (lezing; een staffel die naar beneden afrondt, kan daardoor afvallen). Iedere aandeelhouder heeft ten minste één stem. Bij een andere verdeling heeft niemand meer dan
zes stemmen, of drie als "het maatschappelijk kapitaal" in minder dan honderd aandelen is verdeeld (`aantalAandelen`; het gaat niet om de geplaatste aandelen). -/
@[artikel "2:118" 1, artikel "2:118" 4, artikel "2:118" 5]
def Stemregeling.toegestaan (r : Stemregeling) (aantalAandelen : Nat) : Bool := match r with
  | .plafond l => l.all (fun (gewoon, krijgt) => decide (1 ≤ krijgt ∧ krijgt ≤ gewoon)) && l.all fun (g1, k1) => l.all fun (g2, k2) => !decide (g1 ≤ g2) || decide (k2 * g1 ≤ k1 * g2)
  | .anders l => l.all fun h => decide (1 ≤ h ∧ h ≤ if 100 ≤ aantalAandelen then 6 else 3)

/-- **Een aandeel van € 10 geeft tien keer zoveel stemmen als een van € 1**, en wat overschiet telt niet. Eigen aandelen van de nv stemmen niet. -/
theorem art2_118_tellen : Stemmer.stemmen { aandelen := [1000, 100] } 100 = 11 ∧ Stemmer.stemmen { aandelen := [250] } 100 = 2 ∧ Stemmer.stemmen { aandelen := [100, 100, 100] } 100 = 3 ∧
    Stemmer.stemmen { aandelen := [1000], vennootschapOfDochter := true } 100 = 0 ∧ Stemmer.stemmen { aandelen := [1000], inGebreke := true } 100 = 0 := by decide

/-- **Heeft de nv een tiende van de certificaten teruggekocht, dan stemt het administratiekantoor nog met negen tienden.** Een verdeling waarin één aandeelhouder niets
krijgt, mag niet, ook al blijft het hoogste aantal onder de zes. -/
theorem art2_118_kantoor : Stemmer.stemmen { aandelen := [1000], certificatenBijVennootschap := 100 } 1 = 900 ∧ Stemmer.stemmen { aandelen := [1000] } 1 = 1000 ∧
    (Stemregeling.anders [6, 1]).toegestaan 100 = true ∧ (Stemregeling.anders [6, 0]).toegestaan 100 = false ∧ (Stemregeling.anders [1, 7]).toegestaan 100 = false := by decide

/-- **Een grote aandeelhouder aftoppen mag, hem bevoordelen niet.** Een plafond van vijftig stemmen kan; extra stemmen boven een grens niet. Wil de nv iets heel anders, dan is zes stemmen het hoogste, of drie bij een kleine nv. -/
theorem art2_118_plafond : (Stemregeling.plafond [(10, 10), (50, 50), (100, 50)]).toegestaan 1000 = true ∧ (Stemregeling.plafond [(10, 5), (100, 100)]).toegestaan 1000 = false ∧ (Stemregeling.plafond [(10, 0)]).toegestaan 1000 = false ∧
    (Stemregeling.plafond [(10, 11)]).toegestaan 1000 = false ∧ (Stemregeling.plafond [(10, 10), (10, 9)]).toegestaan 1000 = false ∧ (Stemregeling.plafond [(1, 1), (10, 1)]).toegestaan 1000 = true ∧
    (Stemregeling.anders [6]).toegestaan 100 = true ∧ (Stemregeling.anders [7]).toegestaan 100 = false ∧ (Stemregeling.anders [4]).toegestaan 99 = false ∧ (Stemregeling.anders [3]).toegestaan 99 = true ∧ (Stemregeling.anders [0]).toegestaan 99 = false ∧ (Stemregeling.anders [1]).toegestaan 99 = true := by
  decide

/-- Art. 2:118 lid 7, tweede zin: een vruchtgebruiker of pandhouder stemt nog op een aandeel dat van de nv of een dochter is geworden: alleen als zijn recht ouder is dan dat bezit. -/
@[artikel "2:118" 7]
def art2_118_lid7_blijftStemmen (rechtGevestigd vennootschapSinds : Dag) : Bool := decide (rechtGevestigd < vennootschapSinds)

/-- **De bank die al pand had voordat de nv de aandelen terugkocht, houdt haar stem.** -/
theorem art2_118_lid7_bank (d : Dag) : art2_118_lid7_blijftStemmen d (d + 1) = true ∧ art2_118_lid7_blijftStemmen d d = false := by simp [art2_118_lid7_blijftStemmen]

/-! ## Certificaathouders die zelf willen stemmen (art. 2:118a) -/

/-- Waarom het administratiekantoor een volmacht beperkt, weigert of herroept. -/
@[artikel "2:118a" 2]
inductive Volmachtweigering where
  /-- a: een openbaar bod, of de gerechtvaardigde verwachting daarvan, zonder overeenstemming met de nv. -/
  | bodZonderOvereenstemming
  /-- b: houders die samenwerken verschaffen zoveel van het geplaatste kapitaal. -/
  | blokVan (kapitaal geplaatst : Nat)
  /-- c: naar zijn oordeel is het stemmen "wezenlijk in strijd" met het belang van de nv en haar onderneming. -/
  | wezenlijkInStrijd
  | anders
  deriving DecidableEq, Repr

/-- Wat een bestuurder van het administratiekantoor met de vennootschap te maken heeft (art. 2:118a lid 3). Groepsmaatschappijen van de vennootschap tellen mee. -/
@[artikel "2:118a" 3, artikel "2:118a" 4]
inductive Bestuursband where
  /-- a: "bestuurders of gewezen bestuurders alsmede commissarissen of gewezen commissarissen". -/
  | bestuurderOfCommissaris (gewezen : Bool)
  /-- b: natuurlijke persoon in dienst. -/
  | werknemer
  /-- c. -/
  | vasteAdviseur
  | onafhankelijk
  deriving DecidableEq, Repr

/-- De stemgerechtigde van art. 2:118a: het administratiekantoor. -/
@[artikel "2:118a" 3]
structure Volmachtgever where
  rechtspersoon : Bool := true
  /-- Zijn bestuur: van ieder de band met de vennootschap en het aantal stemmen. -/
  bestuur : List (Bestuursband × Nat) := []
  deriving DecidableEq, Repr

/-- Art. 2:118a lid 3: het kantoor "rechtspersoonlijkheid heeft en de meerderheid van stemmen in het bestuur van de rechtspersoon kan worden uitgebracht door" mensen van de
vennootschap. Stemmen tellen, niet personen. -/
@[artikel "2:118a" 3]
def Volmachtgever.gelieerd (k : Volmachtgever) : Bool :=
  k.rechtspersoon && decide ((k.bestuur.map (·.2)).sum < 2 * ((k.bestuur.filter (·.1 != .onafhankelijk)).map (·.2)).sum)

/-- Art. 2:118a lid 2 en 3: het kantoor mag weigeren: op een van de drie gronden, en alleen als het zelf niet gelieerd is. Het brengt het besluit "gemotiveerd ter kennis van de
certificaathouders en de overige aandeelhouders"; zonder die mededeling werkt de weigering hier niet (lezing; een sanctie noemt lid 2 niet). -/
@[artikel "2:118a" 2, artikel "2:118a" 3]
def Volmachtweigering.toegestaan (w : Volmachtweigering) (gemotiveerdMeegedeeld : Bool) (kantoor : Volmachtgever) : Bool :=
  gemotiveerdMeegedeeld && !kantoor.gelieerd && match w with
    | .bodZonderOvereenstemming | .wezenlijkInStrijd => true
    | .blokVan k g => decide (g ≤ 4 * k)
    | .anders => false

/-- Art. 2:118a lid 1: de certificaathouder krijgt "op zijn verzoek" een volmacht om zelf naar eigen inzicht te stemmen, als de certificaten met medewerking zijn uitgegeven en in ruime zin zijn genoteerd. -/
@[artikel "2:118a" 1]
def art2_118a_volmacht (metMedewerking opVerzoek : Bool) (n : Notering) (geweigerd : Option Volmachtweigering) (gemotiveerd : Bool) (kantoor : Volmachtgever) : Bool :=
  metMedewerking && opVerzoek && n.ruim && !geweigerd.any (·.toegestaan gemotiveerd kantoor)

/-- Art. 2:118a lid 1, laatste zin: "De artikelen 88 lid 4 en 89 lid 4 zijn niet van toepassing": dat het stemrecht door deze volmacht bij een ander ligt, geeft niemand de rechten
van een certificaathouder. -/
@[artikel "2:118a" 1]
def art2_118a_lid1_certificaatrechten (doorVolmacht houderVanBeperktRecht heeftStem onthouden : Bool) : Bool :=
  !doorVolmacht && certificaatrechten houderVanBeperktRecht heeftStem onthouden

/-- Art. 2:118a lid 4: deze bestuurder van het kantoor mag over de weigering en over het stemgedrag meestemmen: niet als hij een van de personen van lid 3 is. -/
@[artikel "2:118a" 4]
def Bestuursband.stemtMee (b : Bestuursband) : Bool := b == .onafhankelijk

/-- **In vredestijd stemt de belegger zelf; bij een vijandig bod mag het administratiekantoor de stem houden**, maar niet als het kantoor vol zit met vrienden van de directie. Wie
niet om een volmacht vraagt, krijgt er geen. -/
theorem art2_118a_vredestijd : let vrij : Volmachtgever := { bestuur := [(.onafhankelijk, 1)] }; let vol : Volmachtgever := { bestuur := [(.vasteAdviseur, 1)] }; let b := Notering.gereglementeerdeMarkt
    art2_118a_volmacht true true b none false vrij = true ∧ art2_118a_volmacht true true b (some .bodZonderOvereenstemming) true vrij = false ∧
    art2_118a_volmacht true true b (some .bodZonderOvereenstemming) true vol = true ∧ art2_118a_volmacht true true b (some .bodZonderOvereenstemming) false vrij = true ∧
    art2_118a_volmacht true true .geen none false vrij = false ∧ art2_118a_volmacht false true b none false vrij = false ∧ art2_118a_volmacht true false b none false vrij = false ∧
    (Volmachtweigering.blokVan 25 100).toegestaan true vrij = true ∧ (Volmachtweigering.blokVan 24 100).toegestaan true vrij = false ∧ Volmachtweigering.wezenlijkInStrijd.toegestaan true vrij = true ∧
    Volmachtweigering.anders.toegestaan true vrij = false ∧ art2_118a_lid1_certificaatrechten true false false false = false ∧ art2_118a_lid1_certificaatrechten false false false false = true := by decide

/-- **Twee van de vijf bestuurders zijn genoeg als zij samen drie van de vijf stemmen hebben.** Precies de helft is geen meerderheid. Ook een oud-commissaris en een werknemer tellen,
en over de volmacht stemmen zij niet mee. Voor een kantoor zonder rechtspersoonlijkheid geldt lid 3 niet. -/
theorem art2_118a_stemmen : let l (k : Nat) : List (Bestuursband × Nat) := [(.bestuurderOfCommissaris true, k), (.werknemer, 1), (.onafhankelijk, 1), (.onafhankelijk, 1), (.onafhankelijk, 0)]
    Volmachtgever.gelieerd { bestuur := l 2 } = true ∧ Volmachtgever.gelieerd { bestuur := l 1 } = false ∧ Volmachtgever.gelieerd { rechtspersoon := false, bestuur := l 2 } = false ∧
    (l 1).map (·.1.stemtMee) = [false, false, true, true, true] ∧ Bestuursband.vasteAdviseur.stemtMee = false := by decide

/-! ## Besluiten (art. 2:120 en 2:128) -/

/-- Waarover wordt gestemd. -/
@[artikel "2:120" 1]
inductive Stemonderwerp where
  | verkiezingVanPersonen | anderVoorstel
  deriving DecidableEq, Repr

/-- De uitslag. -/
@[artikel "2:120" 1]
inductive Uitslag where
  | aangenomen | verworpen | loting
  /-- De statuten wijzen bijvoorbeeld een derde aan. -/
  | volgensStatuten
  deriving DecidableEq, Repr

/-- Art. 2:120 lid 1: de uitslag bij gewone meerderheid. Staken de stemmen, dan beslist bij personen het lot en is een ander voorstel verworpen, tenzij de statuten iets anders regelen. -/
@[artikel "2:120" 1]
def Stemming.uitslag (s : Stemming) (o : Stemonderwerp) (statutenBijStaken : Bool) : Uitslag :=
  if s.volstrekt then .aangenomen
  else if s.uitgebracht = 2 * s.voor && decide (0 < s.uitgebracht) then (if statutenBijStaken then .volgensStatuten else if o == .verkiezingVanPersonen then .loting else .verworpen)
  else .verworpen

/-- Art. 2:120 lid 2 en 3: het vereiste quorum is gehaald. De wet vraagt er geen; vragen de statuten het en is het niet gehaald, dan kan een tweede vergadering besluiten zonder quorum, als de oproeping dat met de reden meldt en de statuten het niet uitsluiten. -/
@[artikel "2:120" 2, artikel "2:120" 3]
def art2_120_quorum (statutenQuorum : Option Nat) (vertegenwoordigd : Nat) (tweedeVergadering oproepingMeldtDat statutenSluitenUit : Bool) : Bool :=
  statutenQuorum.all fun q => decide (q ≤ vertegenwoordigd) || (tweedeVergadering && oproepingMeldtDat && !statutenSluitenUit)

/-- **Bij gelijke stemmen is een voorstel van de baan, maar een benoeming wordt geloot.** Vijf procent opkomst is genoeg, tenzij de statuten meer vragen, en dan nog lukt het meestal de tweede keer. -/
theorem art2_120_staken (k : Nat) : Stemming.uitslag { voor := k + 1, uitgebracht := 2 * (k + 1) } .verkiezingVanPersonen false = .loting ∧ Stemming.uitslag { voor := k + 1, uitgebracht := 2 * (k + 1) } .anderVoorstel false = .verworpen ∧
    Stemming.uitslag { voor := k + 1, uitgebracht := 2 * (k + 1) } .anderVoorstel true = .volgensStatuten ∧ Stemming.uitslag { voor := k + 1, uitgebracht := 2 * k + 1 } .anderVoorstel false = .aangenomen ∧
    Stemming.uitslag { voor := k, uitgebracht := 2 * k + 1 } .verkiezingVanPersonen true = .verworpen ∧ Stemming.uitslag { voor := 0, uitgebracht := 0 } .verkiezingVanPersonen false = .verworpen ∧
    art2_120_quorum none 5 false false false = true ∧ art2_120_quorum (some 50) 49 false false false = false ∧ art2_120_quorum (some 50) 50 false false false = true ∧ art2_120_quorum (some 50) 5 true true false = true ∧ art2_120_quorum (some 50) 5 true false false = false ∧
    art2_120_quorum (some 50) 5 true true true = false ∧ art2_120_quorum (some 50) 5 false true false = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ <;> simp [Stemming.uitslag, Stemming.volstrekt] <;> omega

/-- De gegevens per besluit bij een beursvennootschap. -/
@[artikel "2:120" 5]
structure Stemregistratie where
  /-- a: het aantal aandelen met geldige stemmen. -/ aandelen : Nat
  /-- c: het totale aantal geldige stemmen. -/ stemmen : Nat
  /-- d -/ voor : Nat
  /-- d -/ tegen : Nat
  /-- d -/ onthoudingen : Nat
  deriving DecidableEq, Repr

/-- Art. 2:120 lid 5 onder b en c: het percentage van het geplaatste kapitaal (in honderdsten van een procent), en of de cijfers kloppen: voor en tegen zijn samen alle geldige stemmen. -/
@[artikel "2:120" 5]
def Stemregistratie.verantwoording (r : Stemregistratie) (geplaatst : Nat) : Nat × Bool := (r.aandelen * 10000 / geplaatst, decide (r.voor + r.tegen = r.stemmen))

/-- Art. 2:120 lid 5: "voor elk genomen besluit" stelt een beursvennootschap deze gegevens vast; een andere vennootschap hoeft dat niet. `none`: niets vastgesteld. -/
@[artikel "2:120" 5]
def art2_120_lid5_vastgesteld (n : Notering) (geplaatst : Nat) (besluiten : List (Option Stemregistratie)) : Bool :=
  !n.beurs || besluiten.all (·.any fun r => (r.verantwoording geplaatst).2)

/-- Art. 2:120 lid 4, eerste zin: "Het bestuur van de vennootschap houdt van de genomen besluiten aantekening": van elk besluit (met een nummer) is er een. -/
@[artikel "2:120" 4]
def art2_120_lid4_aangetekend (genomen aantekeningen : List Nat) : Bool := genomen.all aantekeningen.contains

/-- **Van elk besluit komt er een aantekening, bij een beursfonds met de telling erbij.** Eén besluit overslaan kan niet. -/
theorem art2_120_elkBesluit : let r : Stemregistratie := ⟨5000, 5000, 3000, 2000, 0⟩
    art2_120_lid5_vastgesteld .gereglementeerdeMarkt 10000 [some r, some r] = true ∧ art2_120_lid5_vastgesteld .gereglementeerdeMarkt 10000 [some r, none] = false ∧
    art2_120_lid5_vastgesteld .gereglementeerdeMarkt 10000 [some { r with tegen := 1999 }] = false ∧ art2_120_lid5_vastgesteld .multilateraleHandelsfaciliteit 10000 [none] = true ∧
    art2_120_lid4_aangetekend [1, 2] [2, 1] = true ∧ art2_120_lid4_aangetekend [1, 2] [1] = false := by decide

/-- Art. 2:120 lid 4: houders van aandelen en van certificaten met medewerking kunnen de aantekeningen op kantoor inzien; een afschrift kost hooguit de kostprijs. Uitkomst voor deze lezer: de hoogste prijs, of `none`: geen inzage en geen afschrift. -/
@[artikel "2:120" 4]
def art2_120_lid4_afschrift (l : Stukkenlezer) (kostprijs : Nat) : Option Nat := if l == .houder then some kostprijs else none

/-- **Een onthouding is geen stem**, en de notulen zijn, anders dan de jaarstukken, niet gratis. -/
theorem art2_120_onthouding (n : Nat) : (Stemregistratie.mk 5000 5000 3000 2000 n).verantwoording 10000 = (5000, true) ∧ (Stemregistratie.mk 5000 5000 3000 1999 1).verantwoording 10000 = (5000, false) ∧
    art2_120_lid4_afschrift .houder 15 = some 15 ∧ Stukkenlezer.houder.inzage false false false 15 = some 0 ∧ art2_120_lid4_afschrift .ander 15 = none := by
  refine ⟨by simp [Stemregistratie.verantwoording], by decide, by decide, by decide, by decide⟩

/-- Art. 2:128: een besluit buiten vergadering is geldig: de statuten staan het toe, er zijn geen aandelen aan toonder of met medewerking uitgegeven certificaten, en alle stemgerechtigde aandeelhouders stemden voor, schriftelijk of (als de statuten het niet
uitsluiten) elektronisch. Mondeling stemmen kan niet. -/
@[artikel "2:128" 1, artikel "2:128" 2]
def art2_128_buitenVergadering (inStatuten toonderOfCertificaten allenVoor : Bool) (vorm : Schriftvorm) (statutenSluitenElektronischUit : Bool) : Bool :=
  inStatuten && !toonderOfCertificaten && allenVoor && vorm.voldoet statutenSluitenElektronischUit

/-- **In een familie-nv kan een rondje mail genoeg zijn, als niemand tegen is.** Met certificaathouders kan het niet: die moeten kunnen komen meepraten. -/
theorem art2_128_mail : let f := art2_128_buitenVergadering
    f true false true .elektronisch false = true ∧ f true false false .elektronisch false = false ∧ f true true true .papier false = false ∧ f false false true .papier false = false ∧
    f true false true .elektronisch true = false ∧ f true false true .papier true = true ∧ f true false true .mondeling false = false := by decide

/-! ## De statuten wijzigen (art. 2:121–2:127) -/

/-- Een wijziging van de statuten. -/
@[artikel "2:121" 1, artikel "2:121" 2, artikel "2:121" 3]
structure Statutenwijziging where
  /-- De statuten sluiten wijziging (van deze bepaling) uit, of dit is de bepaling die dat doet. -/
  uitgesloten : Bool := false
  /-- De statuten beperken wijziging, bijvoorbeeld met een grotere meerderheid; `some b`: aan die beperking is al dan niet voldaan. Zij geldt ook voor de beperkende bepaling zelf. -/
  beperking : Option Bool := none
  /-- De wijziging voert de kortere oproeping van art. 2:115 lid 3 in; dan is twee derde nodig (art. 2:115 lid 4). -/
  noodbepaling : Bool := false
  stemming : Stemming
  deriving DecidableEq, Repr

/-- Art. 2:121: het besluit is genomen. Wat is uitgesloten, kan toch met algemene stemmen in een voltallige vergadering. -/
@[artikel "2:121" 1, artikel "2:121" 2, artikel "2:121" 3, artikel "2:115" 4]
def Statutenwijziging.aangenomen (w : Statutenwijziging) : Bool :=
  if w.uitgesloten then w.stemming.eenstemmigVoltallig
  else w.beperking.getD true && w.stemming.volstrekt && (!w.noodbepaling || art2_115_lid4_aangenomen w.stemming)

/-- Art. 2:121a: de omzetting van guldens naar euro's: verhogen met een volstrekte meerderheid; verlagen met twee derde als minder dan de helft van het kapitaal er is; en elke soort (ook aandelen met een andere nominale waarde) die erop achteruitgaat, keurt
apart goed, met "een voorafgaand of gelijktijdig goedkeurend besluit". `goedkeuringen`: per benadeelde soort de dag daarvan. -/
@[artikel "2:121a" 1, artikel "2:121a" 2]
def art2_121a_aangenomen (verhoging : Bool) (s : Stemming) (besluitOp : Dag) (goedkeuringen : List (Option Dag)) : Bool :=
  (if verhoging then s.volstrekt else s.zwaarderBijLageOpkomst) && goedkeuringen.all (·.any (· ≤ besluitOp))

/-- **Niets is in steen gebeiteld als iedereen het eens is.** Een verbod om de statuten te wijzigen houdt een meerderheid tegen, maar niet alle aandeelhouders samen. Anders dan bij een vereniging (art. 2:43) is een gewone meerderheid genoeg. -/
theorem art2_121_steen : let s : Stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 40, geplaatst := 100 }
    Statutenwijziging.aangenomen { stemming := s } = true ∧ art2_43_besluit 6 10 true none = false ∧ Statutenwijziging.aangenomen { stemming := s, beperking := some false } = false ∧ Statutenwijziging.aangenomen { stemming := s, beperking := some true } = true ∧
    Statutenwijziging.aangenomen { stemming := s, uitgesloten := true } = false ∧ Statutenwijziging.aangenomen { stemming := { s with voor := 10, vertegenwoordigd := 100 }, uitgesloten := true } = true ∧ Statutenwijziging.aangenomen { stemming := { s with voor := 5 } } = false ∧
    art2_121a_aangenomen true s 100 [] = true ∧ art2_121a_aangenomen false s 100 [] = false ∧ art2_121a_aangenomen true s 100 [some 100, none] = false ∧
    art2_121a_aangenomen false { s with vertegenwoordigd := 50 } 100 [some 100] = true ∧ art2_121a_aangenomen true s 100 [some 101] = false ∧
    Statutenwijziging.aangenomen { stemming := s, noodbepaling := true } = false ∧ Statutenwijziging.aangenomen { stemming := { s with voor := 7 }, noodbepaling := true } = true := by decide

/-- Art. 2:122: het recht dat de statuten aan een ander dan de aandeelhouders als zodanig geven, vervalt door de wijziging: alleen als hij instemt, of als de bevoegdheid tot wijziging bij de toekenning uitdrukkelijk was voorbehouden. -/
@[artikel "2:122"]
def art2_122_rechtVervalt (aandeelhouderAlsZodanig stemtIn voorbehouden : Bool) : Bool := aandeelhouderAlsZodanig || stemtIn || voorbehouden

-- De voorbereiding van het voorstel (art. 2:123 lid 1–4: `Wijzigingsvoorstel`, `art2_123_kanBesluiten`) staat in `NvVermogen.lean`, omdat art. 2:99 lid 7 er ook mee rekent.

/-- Een akte van statutenwijziging. -/
@[artikel "2:124" 1, artikel "2:124" 3, artikel "2:126", artikel "2:127"]
structure Wijzigingsakte where
  besluit : Statutenwijziging
  /-- Een notariële akte, "op straffe van nietigheid" (art. 2:124 lid 1), in het Nederlands; een notarieel proces-verbaal van de vergadering kan ook. De sanctie staat bij de akte en niet bij de taal, maar een
  akte in een andere taal heeft niet de voorgeschreven vorm (art. 3:39) en werkt hier dus ook niet. -/
  notarieelInNederlands : Bool := true
  /-- Het maatschappelijk kapitaal verandert; `some b`: de akte noemt al dan niet het geplaatste deel. -/
  kapitaalGewijzigd : Option Bool := none
  /-- De nv is failliet; `some b`: de curator stemde al dan niet in. -/
  faillissement : Option Bool := none
  /-- Afschrift en gewijzigde statuten liggen bij het handelsregister. -/
  neergelegd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:124 lid 1 en 2:127: de wijziging is van kracht. Zonder notariële akte is zij nietig; in faillissement is toestemming van de curator nodig. -/
@[artikel "2:124" 1, artikel "2:127"]
def Wijzigingsakte.werkt (w : Wijzigingsakte) : Bool := w.besluit.aangenomen && w.notarieelInNederlands && w.faillissement.getD true

/-- Art. 2:124 lid 3 en 2:126: het papierwerk is compleet. -/
@[artikel "2:124" 3, artikel "2:126"]
def Wijzigingsakte.compleet (w : Wijzigingsakte) : Bool := w.kapitaalGewijzigd.getD true && w.neergelegd

/-- Art. 2:124 lid 2: het bestuur mag de akte laten verlijden, ook zonder machtiging. -/
@[artikel "2:124" 2]
def art2_124_lid2_magVerlijden (o : Vennootschapsorgaan) (gemachtigd : Bool) : Bool := o == .bestuur || gemachtigd

/-- Art. 2:124 en 2:6 lid 1: op de wijziging kan de nv zich tegenover een onkundige wederpartij pas beroepen als zij is neergelegd. -/
theorem art2_126_onkundige (d : Dag) (w : Wijzigingsakte) (h : w.neergelegd = false) : w.compleet = false ∧ art2_6_tegenwerpelijk true false (if w.neergelegd then some d else none) d = false := by
  simp [Wijzigingsakte.compleet, h, art2_6_tegenwerpelijk]

/-- **Zonder notaris verandert er niets, en in faillissement niets zonder de curator.** Een beschermd recht van een vakbond in de statuten kan niet zomaar worden geschrapt. -/
theorem art2_124_notaris : let s : Stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 40, geplaatst := 100 }; let w : Wijzigingsakte := { besluit := { stemming := s } }
    w.werkt = true ∧ ({ w with notarieelInNederlands := false } : Wijzigingsakte).werkt = false ∧ ({ w with faillissement := some false } : Wijzigingsakte).werkt = false ∧ ({ w with faillissement := some true } : Wijzigingsakte).werkt = true ∧
    ({ w with besluit := { stemming := { s with voor := 5 } } } : Wijzigingsakte).werkt = false ∧ ({ w with neergelegd := true, kapitaalGewijzigd := some false } : Wijzigingsakte).compleet = false ∧ ({ w with neergelegd := true } : Wijzigingsakte).compleet = true ∧
    ({ w with neergelegd := true, kapitaalGewijzigd := some true } : Wijzigingsakte).compleet = true ∧ art2_124_lid2_magVerlijden .bestuur false = true ∧ art2_124_lid2_magVerlijden .raadVanCommissarissen false = false ∧ art2_124_lid2_magVerlijden .raadVanCommissarissen true = true ∧
    art2_122_rechtVervalt false false false = false ∧ art2_122_rechtVervalt false false true = true ∧ art2_122_rechtVervalt false true false = true ∧ art2_122_rechtVervalt true false false = true := by decide

/-- **Een voorstel dat een week na de oproeping op kantoor kwam, kan niet gewoon worden aangenomen.** Wie een certificaathouder de inzage weigert, heeft hetzelfde probleem. Een geweigerd gratis afschrift is
een fout, maar houdt het besluit niet tegen. Zijn alle aandeelhouders er en allemaal voor, dan kan het altijd. -/
theorem art2_123_tegelijk : let s : Stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 40, geplaatst := 100 }
    art2_123_kanBesluiten {} s = true ∧ art2_123_kanBesluiten { gemeld := false } s = false ∧ art2_123_kanBesluiten { tegelijkNeergelegd := false } s = false ∧
    art2_123_kanBesluiten { woordelijk := false } s = false ∧ art2_123_kanBesluiten { inzageTotAfloop := false } s = false ∧ art2_123_kanBesluiten { inzageAnderen := false } s = false ∧
    art2_123_kanBesluiten { gratisAfschrift := false } s = true ∧ Wijzigingsvoorstel.inOrde {} = true ∧ Wijzigingsvoorstel.inOrde { gratisAfschrift := false } = false ∧
    Wijzigingsvoorstel.inOrde { gratisAfschriftAnderen := false } = false ∧ Wijzigingsvoorstel.inOrde { tegelijkNeergelegd := false } = false ∧
    art2_123_kanBesluiten { gemeld := false, tegelijkNeergelegd := false } { s with voor := 10, vertegenwoordigd := 100 } = true := by decide

/-! ## Grenzen -/

/-- **Wie in gebreke is, mag niets, en alleen aandeelhouders stemmen.** De accountant komt om te antwoorden, niet om te adviseren. -/
theorem art2_117_niets : Aanwezige.aandeelhouder.recht true = ⟨false, false, false, false⟩ ∧ Aanwezige.certificaathouder.recht true = ⟨false, false, false, false⟩ ∧ (Aanwezige.accountant true).recht false = ⟨true, true, false, false⟩ ∧
    Aanwezige.buitenstaander.recht false = ⟨false, false, false, false⟩ := by decide

/-- **Eén te gulle stap maakt het hele plafond ongeldig**, en een voltallig bezochte vergadering is precies honderd procent. -/
theorem art2_118_stap : (Stemregeling.plafond [(10, 11), (20, 12)]).toegestaan 1000 = false ∧ ((Stemregistratie.mk 10000 10000 10000 0 0).verantwoording 10000).1 = 10000 := by decide

end Wetgeving.BurgerlijkWetboek
