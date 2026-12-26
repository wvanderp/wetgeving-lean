import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Bewijs
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Strafbeschikkingsprocedure
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Vonnismededeling
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Aanhouding

/-!
# Wetboek van Strafvordering, Boek 2, titel VI, vierde afdeling: beraadslaging en uitspraak (art. 345–365c)

Bron: BWBR0001903, toestand van 1 juli 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-! ## Wanneer (art. 345–347) -/

/-- Art. 345 lid 1–3: de laatste dag voor de uitspraak: de veertiende na de sluiting. Dit is een termijn voor de rechter; de Algemene termijnenwet is
toegepast zoals elders. -/
@[artikel "345" 1, artikel "345" 2, artikel "345" 3]
def art345_uiterlijk (gesloten : Dag) : Dag := uitersteDag gesloten 14

/-- Art. 345 lid 4: te laat is geen einde van de zaak: hetzelfde college onderzoekt opnieuw. -/
@[artikel "345" 4]
def art345_opnieuw (gesloten uitspraak : Dag) : Bool := decide (art345_uiterlijk gesloten < uitspraak)

/-- Art. 345 lid 2: vervroegen kan alleen in aanwezigheid van de verdachte. -/
@[artikel "345" 2]
def art345_vervroegen (verdachteAanwezig : Bool) : Bool := verdachteAanwezig

/-- Art. 346 en 347: blijkt het onderzoek onvolledig, dan hervatten of de rechter-commissaris inschakelen, als bij schorsing voor onbepaalde tijd. -/
@[artikel "346" 1, artikel "346" 2, artikel "346" 3, artikel "347" 1, artikel "347" 2]
def art346_hervatten (onvolledig bevel : Bool) : Bool := onvolledig && bevel

/-! ## De vragen en hun volgorde (art. 348–352) -/

/-- De antwoorden op de vragen van art. 348 en 350. -/
@[artikel "348", artikel "350"]
structure Beraadslaging where
  /-- Art. 348: de vier voorvragen. -/
  dagvaardingGeldig : Bool := true
  rechterBevoegd : Bool := true
  /-- Art. 349 lid 3: ook niet-ontvankelijk als hij een getuige zonder anonieme status toch niet oproept. -/
  officierOntvankelijk : Bool := true
  geenSchorsingsreden : Bool := true
  /-- Art. 350: de vier hoofdvragen. -/
  bewezen : Bool := true
  strafbaarFeit : Bool := true
  strafbareVerdachte : Bool := true
  /-- Art. 9a Sr: geen straf of maatregel. -/
  geenStrafArt9a : Bool := false
  deriving DecidableEq, Repr

/-- De einduitspraken. -/
@[artikel "349" 1, artikel "351", artikel "352" 1, artikel "352" 2]
inductive Uitspraak where
  | nietigheid
  | onbevoegdheid
  | nietOntvankelijkheid
  | schorsing
  | vrijspraak
  | ontslag
  | veroordeling (strafOfMaatregel : Bool)
  deriving DecidableEq, Repr

/-- **De beslisvolgorde van art. 348–352.** Eerst de voorvragen, dan bewijs, strafbaarheid van het feit, strafbaarheid van de dader, en straf. -/
@[artikel "348", artikel "349" 1, artikel "350", artikel "351", artikel "352" 1, artikel "352" 2]
def Beraadslaging.uitspraak (b : Beraadslaging) : Uitspraak :=
  if !b.dagvaardingGeldig then .nietigheid
  else if !b.rechterBevoegd then .onbevoegdheid
  else if !b.officierOntvankelijk then .nietOntvankelijkheid
  else if !b.geenSchorsingsreden then .schorsing
  else if !b.bewezen then .vrijspraak
  else if !b.strafbaarFeit || !b.strafbareVerdachte then .ontslag
  else .veroordeling (!b.geenStrafArt9a)

/-- Een veroordeling vraagt dat alle zeven vragen goed uitvallen. -/
theorem art350_veroordeling (b : Beraadslaging) (s : Bool) (h : b.uitspraak = .veroordeling s) :
    b.dagvaardingGeldig ∧ b.rechterBevoegd ∧ b.officierOntvankelijk ∧ b.geenSchorsingsreden ∧ b.bewezen ∧ b.strafbaarFeit ∧ b.strafbareVerdachte := by
  obtain ⟨a, b1, c, d, e, f, g, i⟩ := b
  revert h
  cases a <;> cases b1 <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> simp [Beraadslaging.uitspraak]

/-- **Wie het niet heeft gedaan maar ook niet strafbaar zou zijn, wordt vrijgesproken**, niet ontslagen: het bewijs gaat voor. -/
theorem art352_vrijspraakVoorOntslag (b : Beraadslaging) (h : b.bewezen = false) : b.uitspraak ≠ .ontslag ∧ b.uitspraak ≠ .veroordeling true := by
  obtain ⟨a, b1, c, d, e, f, g, i⟩ := b
  cases h
  cases a <;> cases b1 <;> cases c <;> cases d <;> simp [Beraadslaging.uitspraak]

/-- Een ontoerekeningsvatbare (art. 39 Sr) wordt ontslagen, maar kan een maatregel krijgen (art. 37a, 37b en 77s Sr). -/
@[artikel "352" 2]
def art352_maatregelNaOntslag (u : Uitspraak) (art39 voorwaardenVervuld : Bool) : Bool := u == .ontslag && art39 && voorwaardenVervuld

/-- Art. 349 lid 2: verwijzen naar de kantonrechter kan, tenzij primair iets anders ten laste is gelegd. -/
@[artikel "349" 2]
def art349_naarKanton (kantonfeit primairAndersVervolgd : Bool) : Bool := kantonfeit && !primairAndersVervolgd

/-- Art. 349 lid 3: de officier weigert een bevel uit te voeren met een beroep op toegezegde anonimiteit, maar onherroepelijk is beslist dat de getuige
die status niet krijgt: niet-ontvankelijk. -/
@[artikel "349" 3]
def art349_nietOntvankelijk (weigertBevel onherroepelijkGeenStatus : Bool) : Bool := weigertBevel && onherroepelijkGeenStatus

/-! ## Beslag, gegevens en eerdere strafbeschikking (art. 353–356) -/

/-- Art. 353 en 354: bij elke uitspraak over de zaak zelf hoort een beslissing over beslag en ontoegankelijke gegevens die nog lopen. -/
@[artikel "353" 1, artikel "354" 1, artikel "354" 3]
def Uitspraak.beslistOverBeslag : Uitspraak → Bool
  | .vrijspraak | .ontslag | .veroordeling _ => true
  | _ => false

/-- **Bij nietigheid of niet-ontvankelijkheid beslist de strafrechter niet over het beslag**: art. 353 noemt alleen de uitspraken over de zaak zelf. -/
theorem art353_formeleUitspraak : Uitspraak.nietOntvankelijkheid.beslistOverBeslag = false ∧ Uitspraak.nietigheid.beslistOverBeslag = false := by decide

/-- Wat met een niet verbeurdverklaard voorwerp gebeurt (art. 353 lid 2–4). -/
@[artikel "353" 2, artikel "353" 3, artikel "353" 4]
inductive Voorwerplast where
  | naarBeslagene
  | naarRechthebbende
  | bewaren
  deriving DecidableEq, Repr

@[artikel "353" 2]
def art353_last (beslageneRechthebbend anderRechthebbende : Bool) : Voorwerplast :=
  if beslageneRechthebbend then .naarBeslagene else if anderRechthebbende then .naarRechthebbende else .bewaren

/-- Art. 354 lid 2: vernietigen alleen als met de gegevens een feit is begaan en het nodig is om nieuwe te voorkomen; anders terug naar de beheerder. -/
@[artikel "354" 2]
def art354_vernietigen (feitMetGegevens nodigVoorkoming : Bool) : Bool := feitMetGegevens && nodigVoorkoming

/-- Wat de rechter met een eerdere strafbeschikking doet waartegen geen verzet is gedaan (art. 354a lid 1). -/
@[artikel "354a" 1]
inductive Lot354a where
  | moetVernietigen
  | kanVernietigen
  | blijft
  deriving DecidableEq, Repr

/-- Art. 354a lid 1; wat al is uitgevoerd telt mee bij de straf (lid 2). -/
@[artikel "354a" 1, artikel "354a" 2]
def Uitspraak.lotStrafbeschikking : Uitspraak → Lot354a
  | .vrijspraak | .ontslag | .veroordeling _ => .moetVernietigen
  | .nietOntvankelijkheid => .kanVernietigen
  | .nietigheid | .onbevoegdheid | .schorsing => .blijft

/-- **Niet-ontvankelijkheid vernietigt de strafbeschikking na verzet altijd, zonder verzet alleen als de rechter wil** (art. 257f lid 4 tegenover
354a lid 1). -/
theorem art354a_zonderVerzet : Verzetuitspraak.omNietOntvankelijk.vernietigt = true ∧
    Uitspraak.nietOntvankelijkheid.lotStrafbeschikking = .kanVernietigen := by decide

/-- Art. 355: bij een uitvoerbaar verstekvonnis kunnen stukken van overtuiging al terug of vernietigd worden, na een beschrijving door de griffier,
behalve wat de rechtbank uitzondert. -/
@[artikel "355" 1, artikel "355" 2]
def art355_uitvoeren (uitvoerbaar onherroepelijk beschreven uitgezonderd : Bool) : Bool := uitvoerbaar && (onherroepelijk || beschreven) && !uitgezonderd

/-- Art. 356: een vals authentiek stuk wordt vals verklaard en na onherroepelijkheid gemerkt, behalve een akte van de burgerlijke stand. -/
@[artikel "356" 1, artikel "356" 2, artikel "356" 3]
def art356_aantekening (onherroepelijk burgerlijkeStand : Bool) : Bool := onherroepelijk && !burgerlijkeStand

/-! ## Het vonnis (art. 357–359a) -/

/-- Wat het vonnis bevat. -/
@[artikel "357" 1, artikel "357" 2, artikel "358" 1, artikel "358" 2, artikel "358" 3, artikel "358" 4, artikel "359" 1, artikel "359" 2,
  artikel "359" 3]
structure Vonnisinhoud where
  /-- Art. 357: gegevens van de verdachte, rechters en datum; zonder nietigheid. -/
  personalia : Bool := true
  /-- Art. 358 lid 1 en 2. -/
  beslissingen : Bool := true
  /-- Art. 358 lid 3: beslissing op uitdrukkelijke verweren. -/
  beslissingOpVerweren : Bool := true
  /-- Art. 358 lid 4: bij straf of maatregel. -/
  voorschriften : Bool := true
  /-- Art. 359 lid 1. -/
  tenlasteleggingEnVordering : Bool := true
  /-- Art. 359 lid 2, eerste zin. -/
  redenen : Bool := true
  /-- Art. 359 lid 2, tweede zin: redenen om af te wijken van onderbouwde standpunten. -/
  redenenAfwijking : Bool := true
  /-- Art. 359 lid 3. -/
  bewijsmiddelen : Bool := true
  /-- Art. 359 lid 4–7: strafmotivering. -/
  strafmotivering : Bool := true
  deriving DecidableEq, Repr

/-- Art. 358 lid 5 en 359 lid 8: is het vonnis geldig? Ontbreken van de gegevens uit art. 357 maakt niet nietig. -/
@[artikel "358" 3, artikel "358" 4, artikel "358" 5, artikel "359" 1, artikel "359" 2, artikel "359" 4, artikel "359" 5, artikel "359" 6,
  artikel "359" 7, artikel "359" 8]
def Vonnisinhoud.geldig (v : Vonnisinhoud) : Bool :=
  v.beslissingen && v.beslissingOpVerweren && v.voorschriften && v.tenlasteleggingEnVordering && v.redenen && v.redenenAfwijking && v.bewijsmiddelen &&
    v.strafmotivering

/-- Een vonnis zonder de namen van de rechters is niet nietig (art. 357 kent geen sanctie). -/
theorem art357_zonderSanctie : ({ personalia := false } : Vonnisinhoud).geldig = true := by decide

/-- Art. 359 lid 3: volstaat een opgave van de bewijsmiddelen? Bij een bekentenis waarop hij niet terugkwam en zonder pleidooi voor vrijspraak. -/
@[artikel "359" 3]
def art359_opgaveVolstaat (bekend laterAnders vrijspraakBepleit : Bool) : Bool := bekend && !laterAnders && !vrijspraakBepleit

/-- De gevolgen van een onherstelbaar vormverzuim (art. 359a lid 1). -/
@[artikel "359a" 1]
inductive Vormgevolg where
  | strafverlaging
  | bewijsuitsluiting
  | nietOntvankelijk
  deriving DecidableEq, Repr

/-- Het vormverzuim. -/
@[artikel "359a" 1]
structure Vormverzuim where
  inVoorbereidendOnderzoek : Bool
  herstelbaar : Bool
  /-- De wet regelt zelf het gevolg. -/
  gevolgInWet : Bool
  /-- a: het nadeel is met strafverlaging te compenseren. -/
  compenseerbaar : Bool
  /-- b: de resultaten zijn door het verzuim verkregen. -/
  doorVerzuimVerkregen : Bool
  /-- c: geen behandeling volgens een behoorlijke procesorde mogelijk. -/
  geenBehoorlijkProces : Bool
  deriving DecidableEq, Repr

/-- Art. 359a lid 1: mag de rechtbank dit gevolg verbinden? Zij hoeft niet; zij weegt het belang van het voorschrift, de ernst en het nadeel (lid 2) en
motiveert (lid 3). -/
@[artikel "359a" 1, artikel "359a" 2, artikel "359a" 3]
def Vormverzuim.kan (v : Vormverzuim) (g : Vormgevolg) : Bool :=
  v.inVoorbereidendOnderzoek && !v.herstelbaar && !v.gevolgInWet &&
    match g with
    | .strafverlaging => v.compenseerbaar
    | .bewijsuitsluiting => v.doorVerzuimVerkregen
    | .nietOntvankelijk => v.geenBehoorlijkProces

/-- Een verzuim buiten het voorbereidend onderzoek, zoals bij de tenuitvoerlegging, valt niet onder art. 359a. -/
theorem art359a_alleenVoorbereidend (v : Vormverzuim) (g : Vormgevolg) (h : v.inVoorbereidendOnderzoek = false) : v.kan g = false := by
  simp [Vormverzuim.kan, h]

/-! ## De benadeelde partij en de eerdere voorwaardelijke straf (art. 361 en 361a) -/

/-- De vordering van de benadeelde partij. -/
@[artikel "361" 2, artikel "361" 3]
structure Schadevordering where
  /-- Lid 2 a: straf of maatregel, of toepassing van art. 9a Sr. -/
  strafMaatregelOf9a : Bool
  /-- Lid 2 a: een zorgmachtiging of, sinds 1 juli 2025, een rechterlijke machtiging, afgegeven op een grond van art. 2.3 lid 1 onder 1°, 2° of 4° van de Wet
  forensische zorg. -/
  zorgOfRechterlijkeMachtiging : Bool := false
  /-- Lid 2 b: rechtstreeks schade door het bewezen feit, of door een erkend feit ("ad informandum") waarmee rekening is gehouden. -/
  rechtstreekseSchade : Bool
  /-- Lid 3: onevenredige belasting van het strafgeding. -/
  onevenredigeBelasting : Bool := false
  deriving DecidableEq, Repr

/-- Art. 361 lid 1–6: is de benadeelde partij ontvankelijk? De beslissing is gemotiveerd en gaat ook over de kosten; bij een jeugdige gaat de vordering
ten laste van ouders of voogd. -/
@[artikel "361" 1, artikel "361" 2, artikel "361" 3, artikel "361" 4, artikel "361" 5, artikel "361" 6]
def Schadevordering.ontvankelijk (v : Schadevordering) : Bool :=
  (v.strafMaatregelOf9a || v.zorgOfRechterlijkeMachtiging) && v.rechtstreekseSchade && !v.onevenredigeBelasting

/-- **Bij vrijspraak of ontslag zonder maatregel krijgt het slachtoffer in het strafproces nooit iets**, ook als de schade vaststaat; het moet naar de
burgerlijke rechter. -/
theorem art361_geenStraf (v : Schadevordering) (h : v.strafMaatregelOf9a = false) (z : v.zorgOfRechterlijkeMachtiging = false) : v.ontvankelijk = false := by
  simp [Schadevordering.ontvankelijk, h, z]

/-- Art. 361a: de rechtbank beslist ook over de gevraagde uitvoering van een eerdere voorwaardelijke straf, tenzij onbevoegd of niet-ontvankelijk. -/
@[artikel "361a"]
def art361a_beslissen (gevorderd bevoegd ontvankelijk : Bool) : Bool := gevorderd && bevoegd && ontvankelijk

/-! ## Uitspreken, tekenen en afschrift (art. 362–365c) -/

/-- Art. 362–364: openbaar uitgesproken, met officier en griffier; een gedetineerde verdachte is erbij tenzij hij niet kan of wil, en hoort anders het
vonnis van de griffier. Wie aanwezig is, hoort het rechtsmiddel en de termijn. -/
@[artikel "362" 1, artikel "362" 2, artikel "362" 3, artikel "363" 1, artikel "363" 2, artikel "363" 3, artikel "364" 1, artikel "364" 2]
def art363_voorlezen (gedetineerdVoorDitFeit buitenStaat : Bool) : Bool := gedetineerdVoorDitFeit && buitenStaat

/-- Art. 365 lid 1 en 2: ondertekend binnen twee keer vierentwintig uur, in minuten. -/
@[artikel "365" 1, artikel "365" 2]
def art365_ondertekendOpTijd (minuten : Nat) : Bool := decide (minuten ≤ etmaal 2)

/-- Art. 365 lid 3–6: verdachte, raadsman en benadeelde partij krijgen een afschrift; anderen ook, zo nodig geanonimiseerd. Wie geen Nederlands kent
krijgt op verzoek de kern in een begrijpelijke taal, tenzij hij de vertolkte uitspraak bijwoonde of een vertaalde mededeling kreeg. -/
@[artikel "365" 3, artikel "365" 4, artikel "365" 5, artikel "365" 6]
def art365_vertaling (beheerstNederlandsOnvoldoende verzoek vertolkteUitspraak vertaaldeMededeling : Bool) : Bool :=
  beheerstNederlandsOnvoldoende && verzoek && !vertolkteUitspraak && !vertaaldeMededeling

/-- Art. 365 lid 7: binnen veertien dagen naar het openbaar ministerie. -/
@[artikel "365" 7]
def art365_naarOM (uitspraak : Dag) : Dag := uitersteDag uitspraak 14

/-- Het lot van een verkort vonnis (art. 365a en 365c). Tijden in maanden na de uitspraak. -/
@[artikel "365a" 1, artikel "365a" 2, artikel "365c" 1, artikel "365c" 2]
structure VerkortVonnis where
  /-- Na hoeveel maanden een gewoon rechtsmiddel is ingesteld. -/
  rechtsmiddelNa : Option Nat := none
  /-- Een vonnis van art. 410a lid 1 (verlofstelsel). -/
  art410a : Bool := false
  /-- Na hoeveel maanden de officier of de verdachte om aanvulling vroeg. -/
  verzoekNa : Option Nat := none
  /-- De benadeelde partij vraagt erom, met een redelijk belang. -/
  verzoekBenadeelde : Bool := false
  deriving DecidableEq, Repr

/-- Art. 365a lid 1–2 en 365c lid 1–3: moet het vonnis worden aangevuld met de bewijsmiddelen? -/
@[artikel "365a" 1, artikel "365a" 2, artikel "365c" 1, artikel "365c" 2, artikel "365c" 3]
def VerkortVonnis.aanvullen (v : VerkortVonnis) : Bool :=
  (v.rechtsmiddelNa.any (fun m => decide (m ≤ 3)) && !v.art410a) || v.verzoekNa.any (fun m => decide (m ≤ 3)) || v.verzoekBenadeelde

/-- **Wie laat hoger beroep instelt, krijgt een vonnis zonder bewijsmiddelen.** Bij een verstekvonnis dat hij pas na meer dan drie maanden leert kennen
kan het beroep op tijd zijn (art. 408 lid 2), maar is de aanvulling niet verplicht en is ook de termijn van art. 365c verstreken. -/
theorem art365a_laatBeroep (v : VerkortVonnis) (m : Nat) (h : 3 < m) (r : v.rechtsmiddelNa = some m) (z : v.verzoekNa = some m)
    (b : v.verzoekBenadeelde = false) : v.aanvullen = false := by
  have : ¬ m ≤ 3 := by omega
  simp [VerkortVonnis.aanvullen, r, z, b, this]

/-- Art. 365a lid 3 en 365b: aanvulling binnen vier maanden na het rechtsmiddel, drie bij voorlopige hechtenis; ondertekend door een van de rechters of
de voorzitter van het gerecht. -/
@[artikel "365a" 3, artikel "365b" 1, artikel "365b" 2]
def art365a_aanvullenVoor (ingesteld : Dag) (voorlopigeHechtenis : Bool) : Dag := ingesteld + art136_maand (if voorlopigeHechtenis then 3 else 4)

end Wetgeving.WetboekVanStrafvordering
