import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Kinderbescherming

/-!
# Burgerlijk Wetboek Boek 1, titel 15: omgang en informatie (art. 1:377a–1:377g)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Wie omgang met een kind wil. -/
@[artikel "1:377a" 1]
inductive Omgangspartij where
  | ouderMetGezag
  | ouderZonderGezag
  /-- Bijvoorbeeld een grootouder, pleegouder of donor. -/
  | ander (nauwePersoonlijkeBetrekking : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:377a lid 1: het kind heeft recht op omgang met beide ouders en met wie een nauwe persoonlijke betrekking met hem heeft. -/
@[artikel "1:377a" 1]
def Omgangspartij.rechtVanKind : Omgangspartij → Bool
  | .ouderMetGezag | .ouderZonderGezag => true
  | .ander nauw => nauw

/-- Art. 1:377a lid 1, tweede zin: alleen de ouder zonder gezag heeft zelf een recht op omgang én een plicht daartoe. -/
@[artikel "1:377a" 1]
def Omgangspartij.eigenRechtEnPlicht : Omgangspartij → Bool
  | .ouderZonderGezag => true
  | _ => false

/-- **Alleen de ouder zonder gezag heeft zelf een recht op omgang, en hij is er ook toe verplicht**; een grootouder met een nauwe band niet, al heeft het kind recht op omgang met haar. -/
theorem art1_377a_verplicht (p : Omgangspartij) : (p.eigenRechtEnPlicht = true ↔ p = .ouderZonderGezag) ∧ (Omgangspartij.ander true).rechtVanKind = true ∧ (Omgangspartij.ander true).eigenRechtEnPlicht = false := by
  refine ⟨?_, rfl, rfl⟩
  cases p <;> simp [Omgangspartij.eigenRechtEnPlicht]

/-- Lid 2: wie de rechter om een regeling of ontzegging kan vragen. Het kind staat er niet bij; het kan alleen langs art. 1:377g. -/
@[artikel "1:377a" 2]
def Omgangspartij.kanVerzoeken : Omgangspartij → Bool := Omgangspartij.rechtVanKind

/-- Art. 1:377a lid 3: de gronden voor ontzegging. -/
@[artikel "1:377a" 3]
structure Ontzeggingsfeiten where
  /-- Onder a: omgang "zou ernstig nadeel opleveren voor de geestelijke of lichamelijke ontwikkeling van het kind". -/
  ernstigNadeel : Bool := false
  /-- Onder b: de ouder of ander is "kennelijk ongeschikt" of "kennelijk niet in staat" tot omgang; twijfel is niet genoeg. -/
  kennelijkOngeschiktOfNietInStaat : Bool := false
  leeftijdKind : Nat
  /-- Onder c: het kind heeft "bij zijn verhoor van ernstige bezwaren" doen blijken. -/
  ernstigeBezwarenKind : Bool := false
  /-- Onder d: "anderszins in strijd met zwaarwegende belangen van het kind". -/
  strijdMetZwaarwegendeBelangen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:377a lid 3: is er een grond? De rechter ontzegt "slechts" dan. -/
@[artikel "1:377a" 3]
def Ontzeggingsfeiten.ontzeggen (f : Ontzeggingsfeiten) : Bool :=
  f.ernstigNadeel || f.kennelijkOngeschiktOfNietInStaat || (decide (12 ≤ f.leeftijdKind) && f.ernstigeBezwarenKind) || f.strijdMetZwaarwegendeBelangen

/-- **Vanaf twaalf jaar zijn ernstige bezwaren van het kind zelf een grond om de omgang te ontzeggen**; daaronder tellen zij alleen via een van de andere gronden. Elke grond is op zichzelf genoeg. -/
theorem art1_377a_twaalf (l : Nat) : ({ leeftijdKind := 12, ernstigeBezwarenKind := true } : Ontzeggingsfeiten).ontzeggen = true ∧ ({ leeftijdKind := 11, ernstigeBezwarenKind := true } : Ontzeggingsfeiten).ontzeggen = false ∧
    ({ leeftijdKind := 11, ernstigeBezwarenKind := true, ernstigNadeel := true } : Ontzeggingsfeiten).ontzeggen = true ∧ ({ leeftijdKind := l, kennelijkOngeschiktOfNietInStaat := true } : Ontzeggingsfeiten).ontzeggen = true ∧ ({ leeftijdKind := l, strijdMetZwaarwegendeBelangen := true } : Ontzeggingsfeiten).ontzeggen = true ∧
    ({ leeftijdKind := l } : Ontzeggingsfeiten).ontzeggen = false := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> simp [Ontzeggingsfeiten.ontzeggen]

/-- Wat de rechter over de omgang kan beslissen (art. 1:377a lid 2). -/
@[artikel "1:377a" 2]
inductive Omgangsbesluit where
  | regeling
  | ontzegging
  deriving DecidableEq, Repr

/-- Art. 1:377a lid 2 en 3: kan de rechter dit op verzoek van deze persoon beslissen? Ontzeggen alleen op een van de gronden. -/
@[artikel "1:377a" 2, artikel "1:377a" 3]
def Omgangsbesluit.kan (b : Omgangsbesluit) (verzoeker : Omgangspartij) (f : Ontzeggingsfeiten) : Bool := verzoeker.kanVerzoeken && (b == .regeling || f.ontzeggen)

/-- Een beslissing over omgang, "al dan niet voor bepaalde tijd". -/
@[artikel "1:377a" 2]
structure Omgangsbeschikking where
  /-- Met wie het kind volgens deze beslissing wel of geen omgang heeft. -/
  met : String
  besluit : Omgangsbesluit
  /-- De dag waarop de rechter besliste, en die waarop de beslissing gaat werken. -/
  gegeven : Dag
  vanaf : Dag
  /-- De laatste dag; `none`: voor onbepaalde tijd. -/
  totEnMet : Option Dag := none
  deriving DecidableEq, Repr

@[artikel "1:377a" 2]
def Omgangsbeschikking.geldtOp (b : Omgangsbeschikking) (op : Dag) : Bool := decide (b.vanaf ≤ op) && b.totEnMet.all fun d => decide (op ≤ d)

/-- De laatst gegeven beslissing over de omgang met deze persoon die op deze dag al werkt; zij komt in de plaats van de eerder gegeven (art. 1:377e), ook als die pas later zouden ingaan. Bij dezelfde dag telt de laatste in de lijst. -/
@[artikel "1:377a" 2, artikel "1:377e" 1]
def jongsteOmgangsbeschikking (beschikkingen : List Omgangsbeschikking) (naam : String) (op : Dag) : Option Omgangsbeschikking :=
  beschikkingen.foldl (fun j b => if b.met == naam && decide (b.vanaf ≤ op) && j.all (fun x => decide (x.gegeven ≤ b.gegeven)) then some b else j) none

/-- Art. 1:377a lid 1 en 2: is er op deze dag recht op omgang tussen het kind en deze persoon (`naam`)? Het recht bestaat ook zonder regeling, en rust zolang een ontzegging geldt die niet door een latere beslissing is vervangen. -/
@[artikel "1:377a" 1, artikel "1:377a" 2]
def Omgangspartij.rechtOp (p : Omgangspartij) (naam : String) (beschikkingen : List Omgangsbeschikking) (op : Dag) : Bool :=
  p.rechtVanKind && !(jongsteOmgangsbeschikking beschikkingen naam op).any fun b => b.besluit == .ontzegging && b.geldtOp op

/-- **Is de omgang voor een jaar ontzegd, dan is het recht daarna vanzelf terug**, en bij een ontzegging voor onbepaalde tijd zodra de rechter alsnog een regeling geeft. Loopt een regeling af, dan blijft het recht bestaan. Een regeling die eerder was gegeven maar pas later ingaat, zet een ontzegging niet opzij. De ontzegging van de vader raakt oma niet. Een buurman zonder nauwe band kan
niets vragen, en ontzeggen zonder grond kan niemand. -/
theorem art1_377a_bepaaldeTijd (f : Ontzeggingsfeiten) (b : Omgangsbesluit) (h : f.ontzeggen = false) (p : Omgangspartij) : let een : Omgangsbeschikking := { met := "vader", besluit := .ontzegging, gegeven := 10, vanaf := 10, totEnMet := some 20 }; let vader := Omgangspartij.ouderZonderGezag.rechtOp "vader"
    let altijd := { een with totEnMet := none }; let regeling : Omgangsbeschikking := { met := "vader", besluit := .regeling, gegeven := 390, vanaf := 400, totEnMet := some 450 }
    vader [een] 20 = false ∧ vader [een] 21 = true ∧ vader [een] 9 = true ∧ vader [altijd] 5000 = false ∧ vader [altijd, regeling] 399 = false ∧ vader [altijd, regeling] 500 = true ∧ vader [regeling, altijd] 500 = true ∧ vader [regeling, { altijd with gegeven := 480, vanaf := 500 }] 500 = false ∧
    vader [{ regeling with gegeven := 5 }, altijd] 420 = false ∧ vader [altijd, { regeling with gegeven := 10 }] 420 = true ∧ vader [{ regeling with gegeven := 10 }, altijd] 420 = false ∧
    (Omgangspartij.ander true).rechtOp "oma" [altijd] 500 = true ∧ b.kan (.ander false) f = false ∧ Omgangsbesluit.ontzegging.kan p f = false ∧ Omgangsbesluit.regeling.kan (.ander true) f = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, by simp [Omgangsbesluit.kan, h], rfl⟩

/-- Art. 1:377b lid 1: moet de ouder met gezag de ander op de hoogte stellen? Over "gewichtige aangelegenheden met betrekking tot de persoon en het vermogen van het kind", als die ander geen gezag heeft; tenzij de rechter het lid buiten toepassing liet (lid 2). -/
@[artikel "1:377b" 1, artikel "1:377b" 2]
def art1_377b_informeren (gewichtig anderHeeftGezag buitenToepassing : Bool) : Bool := gewichtig && !anderHeeftGezag && !buitenToepassing

/-- Art. 1:377b lid 1: en moet hij hem raadplegen, "zo nodig door tussenkomst van derden"? Als er over zo'n aangelegenheid een beslissing te nemen is. -/
@[artikel "1:377b" 1]
def art1_377b_raadplegen (beslissingTeNemen gewichtig anderHeeftGezag buitenToepassing : Bool) : Bool := beslissingTeNemen && art1_377b_informeren gewichtig anderHeeftGezag buitenToepassing

/-- Van wie een beslissing over informatie uitgaat (art. 1:377b). -/
@[artikel "1:377b" 1, artikel "1:377b" 2]
inductive Informatieverzoeker where
  | ouderMetGezag
  | ouderZonderGezag
  | ambtshalve
  deriving DecidableEq, Repr

/-- Art. 1:377b lid 1, tweede zin: een regeling "op verzoek van een ouder". Uit zichzelf kan de rechter dat alleen langs art. 1:377g. -/
@[artikel "1:377b" 1]
def Informatieverzoeker.kanRegeling (v : Informatieverzoeker) : Bool := v != .ambtshalve

/-- Art. 1:377b lid 2: kan de rechter lid 1 buiten toepassing laten? Alleen als "het belang van het kind zulks vereist", op verzoek van de ouder met gezag of ambtshalve. -/
@[artikel "1:377b" 2]
def Informatieverzoeker.kanUitsluiten (v : Informatieverzoeker) (belangKindVereist : Bool) : Bool := belangKindVereist && v != .ouderZonderGezag

/-- **Over een verhuizing moet de ouder zonder gezag het horen en ook iets kunnen zeggen, tenzij de rechter dat uitsluit.** Zwijgen mag de ander niet omdat het beter uitkomt: het belang van het kind moet het vereisen. -/
theorem art1_377b_zwijgen (v : Informatieverzoeker) (g a b : Bool) : art1_377b_informeren true false false = true ∧ art1_377b_raadplegen true true false false = true ∧ art1_377b_raadplegen false g a b = false ∧ art1_377b_informeren g a true = false ∧ art1_377b_informeren g true b = false ∧
    art1_377b_informeren false a b = false ∧ v.kanUitsluiten false = false ∧ [Informatieverzoeker.ouderMetGezag, .ouderZonderGezag, .ambtshalve].map (·.kanUitsluiten true) = [true, false, true] ∧
    [Informatieverzoeker.ouderMetGezag, .ouderZonderGezag, .ambtshalve].map (·.kanRegeling) = [true, true, false] := by
  refine ⟨rfl, rfl, rfl, by simp [art1_377b_informeren], by simp [art1_377b_informeren], rfl, rfl, by decide, by decide⟩

/-- Een verzoek van een ouder zonder gezag om informatie aan een school, arts of andere derde. -/
@[artikel "1:377c" 1]
structure Informatieverzoek where
  gevraagd : Bool := true
  /-- De vrager is "de niet met het gezag belaste ouder". -/
  ouderZonderGezag : Bool := true
  beroepshalve : Bool := true
  /-- "Belangrijke feiten en omstandigheden die de persoon van het kind of diens verzorging en opvoeding betreffen." -/
  belangrijkOverKindOfOpvoeding : Bool := true
  /-- De derde zou deze informatie "op gelijke wijze" ook geven aan wie het gezag heeft, of bij wie het kind woont. -/
  ookAanGezagsouder : Bool
  belangKindVerzet : Bool := false
  deriving DecidableEq, Repr

/-- Gaat het om informatie waar lid 1 over gaat, gevraagd door de ouder die het noemt? -/
@[artikel "1:377c" 1]
def Informatieverzoek.onderLid1 (i : Informatieverzoek) : Bool := i.gevraagd && i.ouderZonderGezag && i.beroepshalve && i.belangrijkOverKindOfOpvoeding

/-- Art. 1:377c lid 1: de derde moet de informatie geven, tenzij hij haar ook de andere ouder niet zou geven of het belang van het kind zich verzet. -/
@[artikel "1:377c" 1]
def Informatieverzoek.moetGeven (i : Informatieverzoek) : Bool := i.onderLid1 && i.ookAanGezagsouder && !i.belangKindVerzet

/-- Lid 2: "indien de informatie is geweigerd", kan de rechter "op verzoek van de in het eerste lid bedoelde ouder" de verstrekking bevelen, maar nooit tegen het belang van het kind. Dat de derde de informatie ook de andere ouder zou weigeren, is voor de rechter geen dwingende afwijzingsgrond. -/
@[artikel "1:377c" 2]
def art1_377c_lid2_magBevelen (i : Informatieverzoek) (geweigerd verzoekVanDieOuder : Bool) : Bool := i.onderLid1 && geweigerd && verzoekVanDieOuder && !i.belangKindVerzet

/-- **De school hoeft de ouder zonder gezag niet meer te vertellen dan de ouder met gezag, maar de rechter kan haar daartoe wel verplichten.** -/
theorem art1_377c_nietMeer (i : Informatieverzoek) : (i.ookAanGezagsouder = false → i.moetGeven = false) ∧ art1_377c_lid2_magBevelen { ookAanGezagsouder := false } true true = true ∧ (i.moetGeven = true → art1_377c_lid2_magBevelen i true true = true) := by
  refine ⟨fun h => by simp [Informatieverzoek.moetGeven, h], rfl, fun h => ?_⟩
  simp [Informatieverzoek.moetGeven] at h; simp [art1_377c_lid2_magBevelen, h]

/-- **Wie niets heeft gevraagd of niet is geweigerd, kan de rechter niet om een bevel vragen**, en tegen het belang van het kind komt er nooit een. -/
theorem art1_377c_eerstVragen (i : Informatieverzoek) (g v : Bool) : art1_377c_lid2_magBevelen i false v = false ∧ art1_377c_lid2_magBevelen i g false = false ∧ art1_377c_lid2_magBevelen { i with gevraagd := false } g v = false ∧
    art1_377c_lid2_magBevelen { i with belangKindVerzet := true } g v = false ∧ { i with ouderZonderGezag := false }.moetGeven = false ∧ { i with belangrijkOverKindOfOpvoeding := false }.moetGeven = false ∧ { i with beroepshalve := false }.moetGeven = false := by
  simp [art1_377c_lid2_magBevelen, Informatieverzoek.onderLid1, Informatieverzoek.moetGeven]

/-- Art. 1:377d: de omgang begint als de beschikking werkt (zie `gezagsingang`), en bij een beslissing over gezag niet eerder dan dat gezag. -/
@[artikel "1:377d" 1, artikel "1:377d" 2]
def art1_377d_begint (gewijsde : Dag) (voorraadVerzonden : Option Dag) (gezagBegint : Option Dag) : Dag := gezagsingang gewijsde voorraadVerzonden (gezagBegint.getD 0)

/-- **Omgang bij voorraad begint de dag na verzending, maar niet voordat het gezag van de ander begint.** -/
theorem art1_377d_nietEerder (g v : Dag) (b : Option Dag) : art1_377d_begint 100 none none = 100 ∧ art1_377d_begint 100 (some 50) none = 51 ∧ art1_377d_begint 100 (some 50) (some 70) = 70 ∧ v ≤ art1_377d_begint g b (some v) := ⟨rfl, rfl, rfl, Nat.le_max_right _ _⟩

/-- Een ontzegging van omgang. -/
@[artikel "1:377e" 2, artikel "1:377e" 3]
structure Ontzegging where
  gewijsde : Dag
  /-- De duur waarvoor is ontzegd, in jaren; `none`: onbepaald. -/
  jaren : Option Nat := none
  /-- De ouder is verdacht van of veroordeeld voor het doden van de andere ouder. -/
  dodingAndereOuder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:377e lid 3: de langere wachttijd geldt bij doding en een ontzegging van twee jaar of meer. Een ontzegging voor onbepaalde tijd is hier als "twee jaar of meer" gelezen; de tekst zegt dat niet uitdrukkelijk. -/
@[artikel "1:377e" 3]
def Ontzegging.langeWachttijd (o : Ontzegging) : Bool := o.dodingAndereOuder && o.jaren.all (2 ≤ ·)

/-- Wie een nieuwe beslissing vraagt na een ontzegging. -/
@[artikel "1:377e" 1, artikel "1:377e" 2]
inductive Wijzigingsverzoeker where
  | ouder
  | biologischeOuderNauweBetrekking
  | anderNauweBetrekking
  /-- Wie geen ouder is en geen nauwe persoonlijke betrekking tot het kind heeft. -/
  | zonderNauweBetrekking
  deriving DecidableEq, Repr

/-- Art. 1:377e lid 2 en 3: na hoeveel jaar deze persoon zonder nieuwe grond wijziging van een ontzegging kan vragen; `none`: nooit. De twee jaar van lid 3 gelden "op verzoek van de ouder"; de biologische ouder, die lid 2 apart noemt, houdt het jaar van lid 2. -/
@[artikel "1:377e" 2, artikel "1:377e" 3]
def Ontzegging.wachttijd (o : Ontzegging) : Wijzigingsverzoeker → Option Nat
  | .ouder => some (if o.langeWachttijd then 2 else 1)
  | .biologischeOuderNauweBetrekking => some 1
  | .anderNauweBetrekking | .zonderNauweBetrekking => none

/-- Art. 1:377e: kan de rechtbank de ontzegging op dit verzoek wijzigen? `grond` is `wijzigingsgrond`: de omstandigheden zijn nadien gewijzigd, of de rechter ging uit van onjuiste of onvolledige gegevens (lid 1). Zonder die grond "na verloop van" een of twee jaar nadat de beschikking in kracht van gewijsde ging, dus
vanaf de dag na dezelfde datum. Lid 3 zegt "onverminderd het eerste lid", dus nieuwe omstandigheden tellen ook dan meteen. -/
@[artikel "1:377e" 1, artikel "1:377e" 2, artikel "1:377e" 3]
def Ontzegging.wijzigbaar (o : Ontzegging) (door : Wijzigingsverzoeker) (op : Dag) (grond : Bool) : Bool :=
  (grond && door != .zonderNauweBetrekking) || (o.wachttijd door).any fun n => decide (Kalender.jarenLater o.gewijsde n < op)

/-- **Een vader kan een jaar na de ontzegging zonder nieuwe feiten opnieuw proberen, een grootouder nooit.** Het jaar moet helemaal om zijn; met een nieuwe grond kunnen beiden meteen. -/
theorem art1_377e_grootouder (o : Ontzegging) (op : Dag) : let een : Ontzegging := { gewijsde := Datum.nr ⟨2022, 6, 1⟩ }
    o.wijzigbaar .anderNauweBetrekking op false = false ∧ een.wijzigbaar .ouder (Datum.nr ⟨2023, 6, 1⟩) false = false ∧ een.wijzigbaar .ouder (Datum.nr ⟨2023, 6, 2⟩) false = true ∧ een.wijzigbaar .biologischeOuderNauweBetrekking (Datum.nr ⟨2023, 6, 2⟩) false = true ∧
    o.wijzigbaar .ouder op (wijzigingsgrond true false) = true ∧ o.wijzigbaar .anderNauweBetrekking op (wijzigingsgrond false true) = true ∧ o.wijzigbaar .zonderNauweBetrekking op true = false := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩

/-- **Wie wordt verdacht van het doden van de andere ouder, wacht na een ontzegging van twee jaar of langer ook twee jaar**; bij een ontzegging van een jaar gewoon een jaar. Een nieuwe grond telt ook hier meteen. -/
theorem art1_377e_doding (op : Dag) :
    let g := Datum.nr ⟨2022, 6, 1⟩; let nu := Datum.nr ⟨2024, 2, 9⟩; let lang : Ontzegging := { gewijsde := g, jaren := some 2, dodingAndereOuder := true }
    lang.wijzigbaar .ouder nu false = false ∧ lang.wijzigbaar .ouder (Datum.nr ⟨2024, 6, 1⟩) false = false ∧ lang.wijzigbaar .ouder (Datum.nr ⟨2024, 6, 2⟩) false = true ∧ { lang with jaren := some 1 }.wijzigbaar .ouder nu false = true ∧ { lang with jaren := none }.wijzigbaar .ouder nu false = false ∧
      { lang with dodingAndereOuder := false }.wijzigbaar .ouder nu false = true ∧ lang.wijzigbaar .biologischeOuderNauweBetrekking nu false = true ∧ lang.wijzigbaar .ouder op true = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-- Wat er over omgang vastligt (art. 1:377e lid 1). -/
@[artikel "1:377e" 1]
inductive Omgangsvaststelling where
  /-- Een regeling van de rechter. -/
  | regelingRechter
  /-- "Een door de ouders onderling getroffen omgangsregeling." -/
  | onderlingeRegeling
  | ontzegging (o : Ontzegging)
  deriving DecidableEq, Repr

/-- Art. 1:377e lid 1 en 2: kan de rechtbank dit wijzigen? Een regeling alleen op een grond van lid 1; alleen "een beslissing waarbij de omgang is ontzegd" ook door tijdsverloop. -/
@[artikel "1:377e" 1, artikel "1:377e" 2]
def Omgangsvaststelling.wijzigbaar (v : Omgangsvaststelling) (door : Wijzigingsverzoeker) (op : Dag) (grond : Bool) : Bool := match v with
  | .regelingRechter | .onderlingeRegeling => grond && door != .zonderNauweBetrekking
  | .ontzegging o => o.wijzigbaar door op grond

/-- Art. 1:377b lid 3: art. 1:377e geldt ook voor beslissingen over informatie. Gekozen lezing: dat lid 1 buiten toepassing blijft (`uitgesloten`), staat dan gelijk met een ontzegging van omgang, en een regeling met een omgangsregeling. Andere lezing: alleen art. 1:377e lid 1 past hier. Het verzoek is, zoals in art. 1:377b, van een ouder; een ander met een nauwe betrekking heeft hier geen recht op informatie. -/
@[artikel "1:377b" 3]
def art1_377b_wijzigen (uitgesloten : Option Ontzegging) (door : Wijzigingsverzoeker) (op : Dag) (grond : Bool) : Bool := door == .ouder && ((uitgesloten.map Omgangsvaststelling.ontzegging).getD .regelingRechter).wijzigbaar door op grond

/-- **Een afgesproken weekendregeling staat vast tot er iets verandert, hoelang zij ook loopt; een ontzegging niet.** Hetzelfde geldt voor een regeling over informatie, maar die kan alleen een ouder laten wijzigen. -/
theorem art1_377e_weekend (d : Wijzigingsverzoeker) (op : Dag) (g : Bool) : let o : Ontzegging := { gewijsde := Datum.nr ⟨2022, 6, 1⟩ }; let na := Datum.nr ⟨2023, 6, 2⟩
    Omgangsvaststelling.onderlingeRegeling.wijzigbaar d op false = false ∧ Omgangsvaststelling.regelingRechter.wijzigbaar .anderNauweBetrekking op g = g ∧ Omgangsvaststelling.onderlingeRegeling.wijzigbaar .ouder op true = true ∧
    (Omgangsvaststelling.ontzegging o).wijzigbaar .ouder na false = true ∧ art1_377b_wijzigen none d op false = false ∧ art1_377b_wijzigen none .anderNauweBetrekking op true = false ∧ art1_377b_wijzigen none .ouder op true = true ∧ art1_377b_wijzigen (some o) .ouder na false = true ∧ art1_377b_wijzigen (some o) .ouder (na - 1) false = false := by
  refine ⟨rfl, by cases g <;> rfl, rfl, by decide +kernel, by simp [art1_377b_wijzigen, Omgangsvaststelling.wijzigbaar], rfl, rfl, by decide +kernel, by decide +kernel⟩

/-- Art. 1:377g (en 1:253a lid 4): de informele rechtsingang van het kind: vanaf twaalf jaar, of jonger als het zijn belangen redelijk kan waarderen, kan de rechter op zijn wens ambtshalve beslissen of wijzigen. -/
@[artikel "1:377g", artikel "1:253a" 4]
def art1_377g_ambtshalve (steltPrijsOp : Bool) (leeftijd : Nat) (redelijkeWaardering : Bool) : Bool := (AanleidingGezag.kind steltPrijsOp leeftijd redelijkeWaardering).kan

end Wetgeving.BurgerlijkWetboek
