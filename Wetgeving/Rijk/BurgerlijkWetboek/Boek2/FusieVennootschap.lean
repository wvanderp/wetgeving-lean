import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvVergadering
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Fusiebesluit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Jaarrekening
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Kamers

/-!
# Burgerlijk Wetboek Boek 2, titel 7 afdeling 3: fusie van nv en bv, van ruilverhouding tot inzage (art. 2:324–2:329, 2:333 en 2:333a lid 1 en 3)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Deze regels komen naast die van afdeling 2 (`Fusie.lean` en `Fusiebesluit.lean`). Het besluit, de schadeloosstelling en het hele traject (art. 2:330–2:331 en 2:333a
lid 2) staan in `FusieVennootschapBesluit.lean`. Art. 2:332 is vervallen. Wat `Titel7` of `titel7` heet, vraagt geen `Fusie`: afdeling 5 (splitsing) heeft bijna dezelfde tekst.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:325 lid 2 en 3: "de toegekende aandelen" zijn de aandelen die er echt komen. Vervallen oude aandelen door een verzoek om schadeloosstelling (art. 2:330a lid 3), dan komen daar geen nieuwe voor, en mag er ook minder worden
  bijbetaald of ingetrokken. Andere lezing: het bedrag uit het voorstel telt, wat er daarna ook vervalt.
- Art. 2:326 onder a, c, d, e en f: wat zich niet voordoet (geen betalingen, geen intrekking, geen stemrechtloze of winstrechtloze aandelen, geen recht op schadeloosstelling),
  hoeft het voorstel niet te noemen. Andere lezing: het voorstel zegt dan dat het er niet is.
- Art. 2:327: is volgens art. 2:313 lid 3 of 4 geen toelichting nodig, dan vervallen ook deze mededelingen, want zij staan "In de toelichting". Andere lezing: art. 2:313 lid 4
  zet alleen zijn eigen lid 1 opzij, en de mededelingen blijven nodig.
- Art. 2:328 lid 2: is volgens art. 2:313 lid 3 of 4 geen toelichting nodig, dan zijn er geen "mededelingen, bedoeld in artikel 327", en hoeft de accountant daar geen verslag over te maken. Andere
  lezing: alleen art. 2:328 lid 6 zet het verslag opzij, en anders komt er een verslag zonder onderwerp.
- Art. 2:328 lid 1: de accountant moet zeggen óf de ruilverhouding redelijk is; een afkeurend oordeel is ook een verklaring. De tweede volzin laat die keus niet: de som moet genoeg zijn.
- Art. 2:328 lid 1, tweede volzin, bij art. 2:333a: de verklaring is nodig als de verkrijger of de groepsmaatschappij die de aandelen toekent een nv is. Andere lezing: alleen de verkrijger telt.
- Art. 2:328 lid 3: zijn er twee of meer nv's, dan is voor elke gedeelde accountant goedkeuring nodig, ook als hij voor een nv en een bv werkt; het verzoek ("hun") is van de nv's.
  Andere lezing: alleen als twee nv's hem delen.
- Art. 2:333 lid 1 bij meer dan twee partijen: art. 2:326–2:328 vallen alleen weg als de verkrijger elke verdwijnende partij helemaal heeft. Andere lezing: per verdwijnende partij.
- Art. 2:333 lid 2: wat iemand voor rekening van een ander houdt, telt bij die ander en niet bij hemzelf, of hij het nu zelf houdt of zijn dochter. Andere lezing: "rechtstreeks … houdt" is op eigen naam, ook
  voor een ander; dan zou een stroman met twee opdrachtgevers de ruilverhouding overslaan.
- Art. 2:333 lid 2: "indirect" is via een rechtspersoon waarvan hij zelf, rechtstreeks of indirect, alle aandelen heeft. Kent bij art. 2:333a een groepsmaatschappij aandelen toe, dan
  is dit lid er niet voor: dan krijgen aandeelhouders wel aandelen. Andere lezing: alleen wat de verkrijger zelf toekent, telt.
- Art. 2:333 lid 1 en 2: "alle aandelen" zijn ook de aandelen die een vennootschap in zichzelf heeft, en stemrechtloze aandelen van een ander. Heeft de dochter eigen aandelen, dan houdt de moeder niet alle aandelen en blijven art. 2:326–2:328
  gelden (art. 2:331 lid 4 en 2:310 lid 4 gebruiken dezelfde woorden). Andere lezing: art. 2:24d lid 1 telt eigen aandelen niet mee. Maar dat artikel gaat over stemmen en verschaft kapitaal, en lid 2 noemt art. 2:333 niet: dan zouden ook de
  stemrechtloze aandelen van een buitenstaander wegvallen, en raakte hij de accountant kwijt.
- Art. 2:333 lid 2 bij een nieuw opgerichte verkrijger: dan moet er iemand aandelen krijgen, anders heeft de nieuwe vennootschap geen aandeelhouder. Zonder toekenning kan die fusie niet. Andere lezing: het lid sluit dit niet uit, en
  haar aandeelhouder krijgt zijn aandelen dan door de oprichting en niet door een toekenning.
- Art. 2:328 lid 1: wat op de toegekende aandelen is gestort, is hun nominale bedrag min wat volgens de opgave nog moet worden gestort. Is het nominale bedrag niet opgegeven, dan kan de accountant niets verklaren.
- Feiten hebben hier geen standaardwaarde als die een eis stil zou overslaan: wat ontbreekt, is zichtbaar of telt als niet in orde. Van een houder over wie het `Concern` niets zegt, wordt alleen aangenomen dat hij gewone aandelen voor zichzelf heeft.
- Art. 2:333a lid 3: de groepsmaatschappij "geldt … als fuserende rechtspersoon": zij legt neer, kondigt aan, geeft een toelichting en wijst een accountant aan, de termijnen lopen pas als ook zij aankondigde, en haar
  aandeelhouders moeten mee instemmen (art. 2:313 lid 4, 2:315 lid 3 en 2:328 lid 6). Andere lezing: alleen de plichten uit de tweede zin gaan op haar over.
- Art. 2:333a lid 3 met art. 2:312 lid 2 onder e en lid 4, tweede zin: die plichten van de verkrijger rusten ook op de groepsmaatschappij, dus het voorstel zegt ook over haar wie haar bestuur en raad vormen en wat de
  fusie met haar goodwill en uitkeerbare reserves doet. Onderdeel f niet: de cijfers van wie verdwijnt, komen in de jaarrekening van de verkrijger. Andere lezing: deze gegevens gaan naar hun aard alleen over de verkrijger.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Voor welke fusies (art. 2:324 en 2:333) -/

-- `titel7NvOfBv`, `Fusiepartij.vennootschap` en `art2_324_geldt` (art. 2:324), `Fusietoekenning`, `Fusie.eigenDochter` (art. 2:333 lid 1), `Fusie.inEenHand` (lid 2), `Fusie.alleenInzage` (lid 3), `Fusie.groep` (art. 2:333a lid 1),
-- `Fusie.uitkomst`, `Fusie.alleBezit`, `titel7AandeelVervalt` (art. 2:325 lid 4) en `Fusietoelichting` staan in `Fusie.lean`, omdat art. 2:311 lid 2, 2:312 en 2:313 ermee rekenen.

/-- Art. 2:311 lid 2 en 2:313 lid 3: deze verdwijnende partij is een geval van art. 2:333 lid 1 of 2. -/
@[artikel "2:333" 1, artikel "2:333" 2]
def Fusie.geval333 (f : Fusie) (t : Fusietoekenning) (c : Concern) (p : Fusiepartij) : Bool := f.eigenDochter p || f.inEenHand t c

/-- De artikelen van afdeling 3, met waar zij over gaan. -/
@[artikel "2:324", artikel "2:333" 3]
inductive FusieAfdeling3 where
  | ruilverhouding325 | voorstel326 | toelichting327 | accountant328 | inzage329 | besluit330 | schadeloosstelling330a | bestuursbesluit331 | groepsmaatschappij333a
  deriving DecidableEq, Repr

/-- Art. 2:324 en 2:333: dit artikel geldt voor deze fusie. Lid 1 en 2 zetten art. 2:326–2:328 opzij; bij lid 3 is "slechts van toepassing artikel 329".
Gaat de fusie naar een andere lidstaat, dan blijft art. 2:330a buiten toepassing (art. 2:333h lid 1, laatste zin). -/
@[artikel "2:324", artikel "2:333" 1, artikel "2:333" 2, artikel "2:333" 3, artikel "2:333h" 1]
def Fusie.afdeling3 (f : Fusie) (t : Fusietoekenning) (c : Concern) (a : FusieAfdeling3) : Bool :=
  art2_324_geldt f && if f.alleenInzage then a == .inzage329
    else !(f.naarAndereLidstaat && a == .schadeloosstelling330a) && !(f.verdwijnend.all (f.geval333 t c) && [FusieAfdeling3.voorstel326, .toelichting327, .accountant328].contains a)

/-- Alle artikelen van afdeling 3. -/
def FusieAfdeling3.alle : List FusieAfdeling3 :=
  [.ruilverhouding325, .voorstel326, .toelichting327, .accountant328, .inzage329, .besluit330, .schadeloosstelling330a, .bestuursbesluit331, .groepsmaatschappij333a]

/-- **Neemt een bv haar eigen dochter over, dan hoeft er geen accountant te komen**: art. 2:326–2:328 vallen weg, de rest blijft. Dat geldt ook voor een vereniging waarvan zij het enige
lid is. Is er één andere aandeelhouder, of doet er nog een vreemde bv mee, dan geldt alles. Voor twee verenigingen geldt niets. -/
theorem art2_333_lid1_dochter : let p (n : Nat) (v : Rechtsvorm) (h : List Nat) : Fusiepartij := fusiePartij n v h; let bv := Rechtsvorm.beslotenVennootschap
    let f (ps : List Fusiepartij) : Fusie := { partijen := ps, verkrijger := .partij 1 }; let geldt (g : Fusie) := FusieAfdeling3.alle.filter (g.afdeling3 .verkrijger ⟨[], []⟩)
    let zonder := [FusieAfdeling3.ruilverhouding325, .inzage329, .besluit330, .schadeloosstelling330a, .bestuursbesluit331, .groepsmaatschappij333a]
    geldt (f [p 1 bv [8], p 2 bv [1]]) = zonder ∧ geldt (f [p 1 .naamlozeVennootschap [8], p 2 .vereniging [1]]) = zonder ∧ geldt (f [p 1 bv [8], p 2 .cooperatie [1]]) = zonder ∧
    geldt (f [p 1 bv [8], p 2 .onderlingeWaarborgmaatschappij [1]]) = zonder ∧ geldt (f [p 1 bv [8], p 2 bv [1, 9]]) = FusieAfdeling3.alle ∧ geldt (f [p 1 bv [8], p 2 bv [9]]) = FusieAfdeling3.alle ∧
    geldt (f [p 1 bv [8], p 2 bv [1], p 3 bv [9]]) = FusieAfdeling3.alle ∧ geldt { f [p 1 bv [8], p 2 bv [1]] with verkrijger := .nieuw 3 bv } = FusieAfdeling3.alle ∧
    geldt (f [p 1 .vereniging [8], p 2 .vereniging [9]]) = [] ∧ (f [p 1 bv [8], p 2 .stichting [1]]).eigenDochter (p 2 .stichting [1]) = false := by decide

/-- **Zijn twee bv's van dezelfde persoon, dan kan de fusie zonder accountant, als er geen aandelen bij komen.** Het maakt niet uit of hij ze zelf heeft, via een eigen holding, of op
naam van een ander. Heeft een tweede persoon ergens een aandeel, of komen er wel aandelen bij, dan gelden art. 2:326–2:328 gewoon. -/
theorem art2_333_lid2_zusters : let houders (bezit : List Belang) (n : Nat) := (bezit.filter (·.van == n)).map (·.houder)
    let f (bezit : List Belang) : Fusie := { partijen := [1, 2].map fun n => fusiePartij n .beslotenVennootschap (houders bezit n), verkrijger := .partij 1 }; let b (van houder : Nat) : Belang := { houder, van }; let r (van houder voor : Nat) : Belang := { houder, van, houding := .voorRekeningVan voor true }
    let vrij (t : Fusietoekenning) (bezit : List Belang) := [FusieAfdeling3.voorstel326, .toelichting327, .accountant328].all (!(f bezit).afdeling3 t ⟨[], bezit⟩ ·)
    vrij .geen [b 1 9, b 2 9] = true ∧ vrij .verkrijger [b 1 9, b 2 9] = false ∧ vrij (.groepsmaatschappij (fusiePartij 5 .beslotenVennootschap [])) [b 1 9, b 2 9] = false ∧
    vrij .geen [b 1 9, b 2 7, b 7 9] = true ∧ vrij .geen [b 1 9, b 2 7, b 7 9, b 7 4] = false ∧ vrij .geen [b 1 9, r 2 6 9] = true ∧
    vrij .geen [r 1 6 9, r 2 5 9] = true ∧ vrij .geen [b 1 9, r 2 6 4] = false ∧
    vrij .geen [b 1 9, b 2 9, b 2 4] = false ∧ vrij .geen [b 1 9, b 2 4] = false ∧ vrij .geen [b 1 9] = false ∧ vrij .geen [b 1 9, b 2 7, r 7 6 9] = true ∧
    vrij .geen [b 1 9, r 2 6 7, b 7 9] = true ∧ vrij .geen [b 1 9, r 2 7 4, b 7 9] = false ∧
    (f [b 1 9, b 2 9]).afdeling3 .geen ⟨[], [b 1 9, b 2 9]⟩ .ruilverhouding325 = true ∧ (f [b 1 9, b 2 9]).afdeling3 .geen ⟨[], [b 1 9, b 2 9]⟩ .schadeloosstelling330a = true := by decide

/-- **Een stroman met twee opdrachtgevers heeft niet alles in één hand.** Houdt 9 de ene bv voor zichzelf en de andere voor 4, dan gaat de fusie 4 wel degelijk aan. Dat is niet anders als niet 9 maar zijn eigen
holding 7 die andere bv voor 4 houdt. Houdt hij ze allebei voor 4, dan heeft 4 alles. -/
theorem art2_333_lid2_voorEenAnder (b : Bool) : let f (h : Nat) : Fusie := { partijen := [fusiePartij 1 .beslotenVennootschap [9], fusiePartij 2 .beslotenVennootschap [h]], verkrijger := .partij 1 }
    let voor4 (van houder : Nat) : Belang := { houder, van, houding := .voorRekeningVan 4 b }
    (f 9).inEenHand .geen ⟨[], [voor4 2 9]⟩ = false ∧ (f 7).inEenHand .geen ⟨[], [voor4 2 7, { houder := 9, van := 7 }]⟩ = false ∧ (f 9).inEenHand .geen ⟨[], [voor4 1 9, voor4 2 9]⟩ = true ∧
    (f 7).inEenHand .geen ⟨[], [{ houder := 9, van := 7 }]⟩ = true := by cases b <;> decide

/-- **Wie de aandeelhouders van een bv zijn, staat op één plek.** Zijn de aandelen van personen 8 en 9, dan helpt het niet om elders te schrijven dat zij allebei van 9 zijn. Zijn zij wel allebei van 9, dan hoeft dat
niet nog eens te worden gezegd. -/
theorem art2_333_lid2_eenBron : let f (a b : Nat) : Fusie := { partijen := [fusiePartij 1 .beslotenVennootschap [a], fusiePartij 2 .beslotenVennootschap [b]], verkrijger := .partij 1 }
    (f 8 9).inEenHand .geen ⟨[], [{ houder := 9, van := 1 }, { houder := 9, van := 2 }]⟩ = false ∧ (f 9 9).inEenHand .geen ⟨[], []⟩ = true ∧ (f 8 9).inEenHand .geen ⟨[], []⟩ = false ∧ (f 8 9).inEenHand .geen ⟨[], [{ houder := 8, van := 1, houding := .voorRekeningVan 9 true }]⟩ = true ∧
    (f 9 9).inEenHand .geen ⟨[], [{ houder := 4, van := 2 }]⟩ = true := by decide

/-- **Heeft een volle dochter ook aandelen in zichzelf, dan heeft haar moeder niet alle aandelen**, en moet er een accountant komen. Dat is hetzelfde als bij een buitenstaander met stemrechtloze aandelen: art. 2:24d zou die allebei
weglaten, want lid 2 noemt art. 2:333 niet, maar dat artikel gaat niet over "alle aandelen". Ook bij twee bv's van één persoon maken eigen aandelen verschil. -/
theorem art2_333_eigenAandelen : let bv := Rechtsvorm.beslotenVennootschap; let f (een twee : List Nat) : Fusie := { partijen := [fusiePartij 1 bv een, fusiePartij 2 bv twee], verkrijger := .partij 1 }
    let accountant (een twee : List Nat) (t : Fusietoekenning) (bs : List Belang) := (f een twee).afdeling3 t ⟨[], bs⟩ .accountant328
    accountant [8] [1] .verkrijger [] = false ∧ accountant [8] [1, 2] .verkrijger [] = true ∧ accountant [8] [1, 9] .verkrijger [{ houder := 9, van := 2, stemrecht := .statutairStemloosBv }] = true ∧
    accountant [9] [9] .geen [] = false ∧ accountant [9] [9, 2] .geen [] = true ∧ accountant [9, 1] [9] .geen [] = true ∧
    StemrechtVoorTelling.statutairStemloosBv.teltMee "333" = false ∧ StemrechtVoorTelling.statutairStemloosBv.teltMee "333a lid 2" = true := by decide

/-- **Richten twee bv's van dezelfde persoon samen een nieuwe op, dan moet iemand daar aandelen in krijgen.** Anders had de nieuwe bv geen aandeelhouder. De uitweg van art. 2:333 lid 2 is er alleen als de verkrijger al bestond. -/
theorem art2_333_lid2_nieuw (f : Fusie) (t : Fusietoekenning) (c : Concern) (n : Nat) (v : Rechtsvorm) (h : f.verkrijger = .nieuw n v) : f.inEenHand t c = false ∧
    (let g : Fusie := { partijen := [fusiePartij 1 .beslotenVennootschap [9], fusiePartij 2 .beslotenVennootschap [9]], verkrijger := .partij 1 }; g.inEenHand .geen ⟨[], []⟩ = true) := by
  refine ⟨?_, by decide⟩
  simp [Fusie.inEenHand, h, Fusieverkrijger.bestaat]

/-- **Slokt een stichting of vereniging haar eigen bv op, dan geldt van deze afdeling alleen de inzage van art. 2:329.** Dat is geen toeval: zij mag volgens art. 2:310 met geen andere nv of
bv fuseren dan met een waarvan zij alle aandelen heeft. Het geldt dus voor elke toegestane fusie waarin de verkrijger geen vennootschap is. -/
theorem art2_333_lid3_altijd (f : Fusie) (t : Fusietoekenning) (c : Concern) (a : FusieAfdeling3) (v : Fusiepartij) (hv : v ∈ f.partijen)
    (hk : f.verkrijger = .partij v.nummer) (hr : v.vennootschap = false) (uniek : ∀ w ∈ f.partijen, w.nummer = v.nummer → w = v) (hm : f.toegestaan = true) :
    f.afdeling3 t c a = (art2_324_geldt f && a == .inzage329) := by
  have hz : f.alleenInzage = true := by
    simp only [Fusie.toegestaan, Bool.and_eq_true, art2_310_vormen, hk, List.any_eq_true] at hm
    obtain ⟨_, w, hw, hn, hall⟩ := hm
    have hwv := uniek w hw (by simpa using hn)
    subst hwv
    simp only [Fusie.alleenInzage, List.any_eq_true]
    refine ⟨w, hv, ?_⟩
    simp only [hk, hr, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hall ⊢
    refine ⟨⟨by simp, trivial⟩, fun p hp => ?_⟩
    rcases hall p hp with hs | hl
    · left
      simp only [Fusiepartij.vennootschap, titel7NvOfBv] at hr ⊢
      simp only [Rechtsvorm.zelfdeInTitel7, hr, Bool.and_false, Bool.or_false, beq_iff_eq] at hs
      rw [hs]; exact hr
    · right
      simp only [Fusie.viaLid4, List.any_eq_true, Bool.and_eq_true] at hl
      obtain ⟨u, hu, hk', h4⟩ := hl
      have : u = w := uniek u hu (by rw [hk] at hk'; simpa using (by simpa using hk' : w.nummer = u.nummer).symm)
      rw [← this]; exact h4
  simp [Fusie.afdeling3, hz]

/-- **Bij een stichting die haar eigen bv opslokt, gelden accountant, tweederdemeerderheid en schadeloosstelling niet.** -/
theorem art2_333_lid3_stichting : let f (v : Rechtsvorm) (h : List Nat) : Fusie := { partijen := [fusiePartij 1 v [], fusiePartij 2 .naamlozeVennootschap h], verkrijger := .partij 1 }
    [Rechtsvorm.stichting, .vereniging, .cooperatie, .onderlingeWaarborgmaatschappij].all (fun v => FusieAfdeling3.alle.filter ((f v [1]).afdeling3 .verkrijger ⟨[], []⟩) == [.inzage329]) = true ∧
    (f .stichting [9]).alleenInzage = false ∧ (f .beslotenVennootschap [1]).alleenInzage = false ∧ (f .stichting [1]).eigenDochter (fusiePartij 2 .naamlozeVennootschap [1]) = false := by decide

/-! ## Een groepsmaatschappij geeft de aandelen (art. 2:333a lid 1 en 3) -/

/-- Art. 2:333a lid 3, eerste zin: alle fuserende rechtspersonen: de partijen, en de groepsmaatschappij die "naast de verkrijgende vennootschap als fuserende rechtspersoon" geldt. -/
@[artikel "2:333a" 3]
def Fusie.fuserend (f : Fusie) (t : Fusietoekenning) : List Fusiepartij := f.partijen ++ (f.groep t).toList

/-- De fusie met de groepsmaatschappij als partij, voor regels die vragen wie er meedoet. Niet voor de vraag wie verdwijnt: dat doet zij niet. -/
@[artikel "2:333a" 3]
def Fusie.metGroep (f : Fusie) (t : Fusietoekenning) : Fusie := { f with partijen := f.fuserend t }

/-- De vennootschappen en alle aandelen, met de houders uit de partijen en de groepsmaatschappij zelf (`Fusie.alleBezit`). -/
@[artikel "2:333a" 2, artikel "2:331" 3]
def Fusie.concern (f : Fusie) (t : Fusietoekenning) (c : Concern) : Concern := { c with belangen := (f.metGroep t).alleBezit c }

/-- **Een stichting die haar eigen bv overneemt, kan geen zuster de aandelen laten geven**, en twee verenigingen ook niet: art. 2:333a geldt daar niet. Dat is altijd hetzelfde als de vraag of de afdeling dat artikel
toelaat. -/
theorem art2_333a_lid1_nietBijLid3 (f : Fusie) (p : Fusiepartij) (c : Concern) : (f.groep (.groepsmaatschappij p)).isSome = f.afdeling3 (.groepsmaatschappij p) c .groepsmaatschappij333a ∧
    (let g (a b : Rechtsvorm) (h : Nat) := ({ partijen := [fusiePartij 1 a [], fusiePartij 2 b [h]], verkrijger := .partij 1 } : Fusie).groep (.groepsmaatschappij (fusiePartij 5 .beslotenVennootschap []));
      (g .stichting .beslotenVennootschap 1).isNone = true ∧ (g .vereniging .vereniging 9).isNone = true ∧ (g .beslotenVennootschap .beslotenVennootschap 1).isSome = true) := by
  refine ⟨?_, by decide⟩
  simp only [Fusie.groep, Fusie.afdeling3, Fusietoekenning.groep]
  cases art2_324_geldt f <;> cases f.alleenInzage <;> simp

/-- Bv 1, helemaal van haar moeder 5, neemt bv 2 van persoon 9 over. -/
def fusieGroepsvoorbeeld : Fusie := { partijen := [fusiePartij 1 .beslotenVennootschap [5], fusiePartij 2 .beslotenVennootschap [9]], verkrijger := .partij 1 }

/-- Moeder 5, van persoon 4, geeft de aandelen. -/
def fusieMoeder (vorm : Rechtsvorm) : Fusietoekenning := .groepsmaatschappij (fusiePartij 5 vorm [4])

/-- Een bepaling met plichten voor de verkrijger. `lid` 0: het artikel heeft geen leden. -/
@[artikel "2:333a" 3]
inductive FusieBepaling where
  | art (nummer lid : Nat) (onder : String := "")
  | art330a (lid : Nat)
  deriving DecidableEq, Repr

/-- Art. 2:333a lid 3, tweede zin: op de groepsmaatschappij rusten de verplichtingen van de verkrijger uit "de artikelen 312 tot en met 329 en 330a lid 1", "met uitzondering van … de
artikelen 316, 317, 318 lid 4, 321 lid 2 en lid 4, 323, lid 7". Art. 2:328 lid 3 staat in `titel7ZelfdeAccountantMag`. -/
@[artikel "2:333a" 3]
def FusieBepaling.ookVoorGroepsmaatschappij : FusieBepaling → Bool
  | .art n l _ => decide (312 ≤ n) && decide (n ≤ 329) && !(n == 316 || n == 317 || (n == 318 && l == 4) || (n == 321 && (l == 2 || l == 4)) || (n == 323 && l == 7))
  | .art330a l => l == 1

/-- Art. 2:333a lid 2, tweede zin: "De artikelen 317, leden 1 tot en met 4, 330 en 331 zijn op het besluit van de groepsmaatschappij van overeenkomstige toepassing." -/
@[artikel "2:333a" 2]
def FusieBepaling.voorBesluitGroepsmaatschappij : FusieBepaling → Bool
  | .art n l _ => (n == 317 && decide (1 ≤ l) && decide (l ≤ 4)) || n == 330 || n == 331
  | .art330a _ => false

/-- Art. 2:333a lid 3, derde zin: "De artikelen 312 lid 2 onder b, 320, 325 lid 3, 326 lid 1 onder b en 330a lid 1 gelden alsdan niet voor de verkrijgende vennootschap." Art. 2:326 heeft
geen leden; bedoeld is onderdeel b. -/
@[artikel "2:333a" 3]
def FusieBepaling.nietVoorVerkrijger : FusieBepaling → Bool
  | .art n l o => (n == 312 && l == 2 && o == "b") || n == 320 || (n == 325 && l == 3) || (n == 326 && o == "b")
  | .art330a l => l == 1

/-- Art. 2:333a lid 2 en 3: wie zich aan deze bepaling moet houden: de verkrijger, de groepsmaatschappij, of allebei. Voor de groepsmaatschappij zijn dat de verplichtingen van lid 3, en voor haar eigen besluit de bepalingen
van lid 2. -/
@[artikel "2:333a" 2, artikel "2:333a" 3]
def Fusie.dragers (f : Fusie) (t : Fusietoekenning) (b : FusieBepaling) : List Nat := match f.groep t with
  | none => [f.verkrijger.nummer]
  | some g => (if b.nietVoorVerkrijger then [] else [f.verkrijger.nummer]) ++ if b.ookVoorGroepsmaatschappij || b.voorBesluitGroepsmaatschappij then [g.nummer] else []

/-- **Geeft de moeder van de verkrijger de aandelen, dan doet zij voor een groot deel zelf mee aan de fusie.** Zij legt stukken neer, schrijft in en besluit, net als de verkrijger. Alleen zij geeft een gelijkwaardig
recht en trekt aandelen in, en voor de vraag of aandeelhouders schadeloosstelling kunnen vragen telt alleen haar rechtsvorm; wie die betaalt, volgt uit art. 2:330a lid 3 (`titel7SchadeloosstellingVan`). Schuldeisers,
registergoederen, wettelijke reserves en de regels voor een stichting of icbe (art. 2:317 lid 5 en 6) blijven bij de verkrijger. Zonder groepsmaatschappij draagt de verkrijger alles.
De plichten van lid 3 lopen van art. 2:312 tot en met 2:329; dat art. 2:330 ook voor haar besluit geldt, komt alleen door lid 2. -/
theorem art2_333a_lid3_verdeling : let f := fusieGroepsvoorbeeld; let d := f.dragers (fusieMoeder .naamlozeVennootschap)
    [FusieBepaling.art 312 1, .art 312 2 "a", .art 314 1, .art 314 2, .art 314 3, .art 318 3, .art 321 1, .art 321 3, .art 323 6, .art 325 2, .art 326 0 "a", .art 328 1, .art 329 0].all (d · == [1, 5]) = true ∧
    [FusieBepaling.art 317 1, .art 317 2, .art 317 3, .art 317 4, .art 330 1, .art 330 3, .art 331 3].all (d · == [1, 5]) = true ∧
    [FusieBepaling.art 312 2 "b", .art 320 1, .art 320 2, .art 325 3, .art 326 0 "b", .art330a 1].all (d · == [5]) = true ∧
    [FusieBepaling.art 316 1, .art 316 4, .art 317 5, .art 317 6, .art 318 4, .art 321 2, .art 321 4, .art 323 7, .art 311 1, .art330a 2].all (d · == [1]) = true ∧
    [311, 312, 329, 330].map (fun n => (FusieBepaling.art n 1).ookVoorGroepsmaatschappij) = [false, true, true, false] ∧ (FusieBepaling.art 330 1).voorBesluitGroepsmaatschappij = true ∧
    f.dragers .verkrijger (.art 320 1) = [1] ∧ f.dragers .geen (.art 316 1) = [1] := by decide

/-- **Art. 2:333a lid 3 noemt "326 lid 1 onder b", maar art. 2:326 heeft geen leden.** Bedoeld is onderdeel b, over de winst: wie aandeelhouder van de moeder wordt, deelt in haar winst en
niet in die van de verkrijger. De andere onderdelen gelden voor allebei. -/
@[verkeerdeVerwijzing in "2:333a" lid 3, staat "2:326" lid 1 onder "b", bedoeld "2:326" onder "b"]
theorem art2_333a_lid3_zonderLid (l : Nat) : (FusieBepaling.art 326 l "b").nietVoorVerkrijger = true ∧
    ["a", "c", "d", "e", "f"].all (fun o => !(FusieBepaling.art 326 l o).nietVoorVerkrijger && (FusieBepaling.art 326 l o).ookVoorGroepsmaatschappij) = true := by
  simp [FusieBepaling.nietVoorVerkrijger, FusieBepaling.ookVoorGroepsmaatschappij]

/-- De rechtsvorm van de verkrijger. -/
@[artikel "2:328" 1, artikel "2:330a" 1]
def Fusie.verkrijgersvorm (f : Fusie) : Option Rechtsvorm := match f.verkrijger with
  | .partij n => (f.partijen.find? (·.nummer == n)).map (·.vorm)
  | .nieuw _ v => some v

/-- Art. 2:330a lid 1: de rechtsvorm van "de verkrijgende vennootschap, of bij toepassing van artikel 333a de groepsmaatschappij die de aandelen toekent". -/
@[artikel "2:330a" 1, artikel "2:333a" 3]
def Fusie.toekennersvorm (f : Fusie) (t : Fusietoekenning) : Option Rechtsvorm := ((f.groep t).map (·.vorm)).or f.verkrijgersvorm

/-- De fuserende vennootschappen, met de groepsmaatschappij die aandelen toekent (art. 2:333a lid 3). -/
@[artikel "2:325" 4, artikel "2:333a" 3]
def Fusie.vennootschappen (f : Fusie) (t : Fusietoekenning) : List Nat := ((f.fuserend t).filter (·.vennootschap)).map (·.nummer)

/-! ## De ruilverhouding (art. 2:325) -/

/-- Waarvan de prijs wordt gebruikt. -/
@[artikel "2:325" 1]
inductive Titel7Koersbron where
  | aandelen | certificaten
  deriving DecidableEq, Repr

/-- Een ruilverhouding die van een prijs afhangt. -/
@[artikel "2:325" 1]
structure Titel7Koersafspraak where
  /-- De vennootschap van wier aandelen of certificaten de prijs telt. -/
  vennootschap : Nat
  van : Titel7Koersbron
  /-- De markt waarvan de prijs telt. -/
  markt : Notering
  /-- "op een of meer … tijdstippen", als dag, en of het voorstel ze bepaalt. -/
  tijdstippen : List Dag
  inVoorstelBepaald : Bool
  deriving DecidableEq, Repr

/-- Art. 2:325 lid 1: de ruilverhouding mag van deze prijs afhangen: van de aandelen "onderscheidenlijk certificaten" die zelf zijn toegelaten, "op die markt", op tijdstippen "gelegen voor de
dag waarop de fusie van kracht wordt". `aandelen` en `certificaten`: waar die van de betrokken vennootschap worden verhandeld. Medewerking aan de certificaten is niet nodig. -/
@[artikel "2:325" 1]
def Titel7Koersafspraak.mag (k : Titel7Koersafspraak) (aandelen certificaten : Notering) (vanKracht : Dag) : Bool :=
  let notering := match k.van with | .aandelen => aandelen | .certificaten => certificaten
  notering.ruim && k.markt == notering && !k.tijdstippen.isEmpty && k.tijdstippen.all (· < vanKracht) && k.inVoorstelBepaald

/-- **Bij een beursfonds kan de slotkoers van de dag van de akte nog tellen, die van de dag erna niet.** De fusie werkt pas vanaf die dag erna. Een notering in New York of op een multilaterale
handelsfaciliteit is ook goed. Staan alleen de certificaten op de beurs, dan telt alleen hun prijs, ook als de vennootschap niet aan die certificaten meewerkte. -/
theorem art2_325_lid1_koers (n : Notering) : let akte := Datum.nr ⟨2026, 10, 2⟩; let k (n : Notering) : Titel7Koersafspraak := { vennootschap := 2, van := .aandelen, markt := n, tijdstippen := [akte - 7, akte], inVoorstelBepaald := true }; let m := Notering.gereglementeerdeMarkt
    (k n).mag n .geen (titel7VanKracht akte) = (n != .geen) ∧ { k m with tijdstippen := [akte - 7, akte + 1] }.mag m .geen (titel7VanKracht akte) = false ∧
    { k m with tijdstippen := [] }.mag m .geen (titel7VanKracht akte) = false ∧ { k m with inVoorstelBepaald := false }.mag m .geen (titel7VanKracht akte) = false ∧
    (k m).mag .geen m (titel7VanKracht akte) = false ∧ { k m with van := .certificaten }.mag .geen m (titel7VanKracht akte) = true ∧ { k m with van := .certificaten }.mag m .geen (titel7VanKracht akte) = false ∧
    (k m).mag .multilateraleHandelsfaciliteit .geen (titel7VanKracht akte) = false ∧ (m.metMedewerking false false).ruim = false := by cases n <;> decide +kernel

/-- Art. 2:325 lid 1: de koersafspraak gaat over aandelen of certificaten "in het kapitaal van een te fuseren vennootschap" en mag. `genoteerd`: per vennootschap waar haar aandelen en haar certificaten worden verhandeld. -/
@[artikel "2:325" 1]
def Fusie.koersafspraakMag (f : Fusie) (t : Fusietoekenning) (k : Titel7Koersafspraak) (genoteerd : Nat → Notering × Notering) (vanKracht : Dag) : Bool :=
  (f.vennootschappen t).contains k.vennootschap && k.mag (genoteerd k.vennootschap).1 (genoteerd k.vennootschap).2 vanKracht

/-- **De koers van een ander bedrijf bepaalt niet hoeveel aandelen iemand krijgt.** Het moet een van de fuserende vennootschappen zijn die op de beurs staat; een moeder die de aandelen geeft, telt ook mee. -/
theorem art2_325_lid1_welkeVennootschap : let f := fusieGroepsvoorbeeld; let d := Datum.nr ⟨2026, 10, 2⟩; let k (n : Nat) : Titel7Koersafspraak := { vennootschap := n, van := .aandelen, markt := .gereglementeerdeMarkt, tijdstippen := [d - 7], inVoorstelBepaald := true }
    let op (ns : List Nat) (n : Nat) : Notering × Notering := (if ns.contains n then .gereglementeerdeMarkt else .geen, .geen)
    f.koersafspraakMag .verkrijger (k 2) (op [2]) d = true ∧ f.koersafspraakMag .verkrijger (k 7) (op [7]) d = false ∧ f.koersafspraakMag .verkrijger (k 2) (op [1]) d = false ∧
    f.koersafspraakMag .verkrijger (k 5) (op [5]) d = false ∧ f.koersafspraakMag (fusieMoeder .naamlozeVennootschap) (k 5) (op [5]) d = true := by decide +kernel

/-- Art. 2:325 lid 2: geld en schuldvorderingen uit de ruilverhouding mogen samen "een tiende van het nominale bedrag van de toegekende aandelen niet te boven gaan". -/
@[artikel "2:325" 2]
def titel7BijbetalingMag (geld schuldvorderingen nominaalToegekend : Nat) : Bool := decide (10 * (geld + schuldvorderingen) ≤ nominaalToegekend)

/-- **Bij 10.000 euro aan nieuwe aandelen mag er hoogstens 1.000 euro bij, in geld en schuldbrieven samen.** Alleen geld geven en geen aandelen kan niet. -/
theorem art2_325_lid2_tiende : titel7BijbetalingMag 1000 0 10000 = true ∧ titel7BijbetalingMag 1001 0 10000 = false ∧ titel7BijbetalingMag 600 400 10000 = true ∧
    titel7BijbetalingMag 600 401 10000 = false ∧ titel7BijbetalingMag 1 0 0 = false ∧ titel7BijbetalingMag 0 0 0 = true := by decide

/-- Intrekking van aandelen bij de akte. -/
@[artikel "2:325" 3]
structure Titel7Intrekking where
  bijAkte : Bool
  /-- De vennootschap in wier kapitaal de aandelen zijn. -/
  inKapitaalVan : Nat
  /-- Per houder hoeveel aandelen worden ingetrokken, en hun nominale bedrag samen. -/
  ingetrokken : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr

/-- Art. 2:325 lid 3: de intrekking mag: "Bij de akte", alleen aandelen van deze houders, en samen "tot ten hoogste het bedrag van de aandelen die zij toekent aan haar nieuwe aandeelhouders" (`toegekend`, nominaal). Een
besluit, verzet of uitkeringstoets vraagt deze regel niet: "De artikelen 99, 100, 208 en 216 gelden niet voor dit geval." -/
@[artikel "2:325" 3]
def Titel7Intrekking.mag (i : Titel7Intrekking) (houders : List Nat) (toegekend : Nat) : Bool :=
  i.bijAkte && i.ingetrokken.all (houders.contains ·.1) && decide ((i.ingetrokken.map (·.2.2)).sum ≤ toegekend)

/-- Hoeveel aandelen dit samen zijn. `none`: van een van deze belangen is het aantal niet opgegeven. -/
@[artikel "2:325" 3, artikel "2:330a" 1]
def titel7AantalVan (bs : List Belang) : Option Nat := bs.foldr (fun b n => b.aantal.bind fun a => n.map (a + ·)) (some 0)

/-- Art. 2:325 lid 3 en 2:333a lid 3: de verkrijgende vennootschap, of in haar plaats de groepsmaatschappij, trekt aandelen in haar eigen kapitaal in die "zij zelf of een andere fuserende vennootschap houdt", en van elke
houder dus niet meer dan het aantal en het nominale bedrag dat die heeft. Is dat niet opgegeven, dan kan het niet. Een nieuw opgerichte verkrijger heeft nog geen aandelen om in te trekken. -/
@[artikel "2:325" 3, artikel "2:333a" 3]
def Fusie.intrekkingMag (f : Fusie) (t : Fusietoekenning) (c : Concern) (toegekend : Nat) (i : Titel7Intrekking) : Bool :=
  (f.dragers t (.art 325 3)).contains i.inKapitaalVan && (f.vennootschappen t).contains i.inKapitaalVan && i.mag (f.vennootschappen t) toegekend &&
    i.ingetrokken.all fun (h, _) =>
      let heeft := (f.concern t c).belangen.filter fun b => b.van == i.inKapitaalVan && b.houder == h; let weg := i.ingetrokken.filter (·.1 == h)
      !heeft.isEmpty && (titel7AantalVan heeft).any ((weg.map (·.2.1)).sum ≤ ·) && decide ((weg.map (·.2.2)).sum ≤ (heeft.map (·.kapitaal)).sum)

/-- **De verkrijger kan haar eigen aandelen inruilen voor de nieuwe zonder besluit en zonder op schuldeisers te wachten.** Buiten een fusie heeft een nv een besluit nodig (art. 2:99) en twee
maanden geduld (art. 2:100), en een bv een besluit (art. 2:208) en voor terugbetaling de goedkeuring van haar bestuur (art. 2:216). Hier telt alleen dat er niet meer verdwijnt dan er bij komt, en dat het echt aandelen van
een fuserende vennootschap zijn. -/
theorem art2_325_lid3_zonderBesluit : let p (n : Nat) (h : List Nat) : Fusiepartij := fusiePartij n .beslotenVennootschap h; let f : Fusie := { partijen := [p 1 [8, 1, 2], p 2 [9]], verkrijger := .partij 1 }
    let i : Titel7Intrekking := { bijAkte := true, inKapitaalVan := 1, ingetrokken := [(1, 30, 300), (2, 20, 200)] }; let d := Datum.nr ⟨2026, 9, 1⟩; let b (van houder : Nat) : Belang := { houder, van, aantal := some 30, kapitaal := 300 }; let c : Concern := ⟨[], [b 1 8, b 1 1, b 1 2, b 2 9, b 2 1, b 2 2]⟩
    let tegen : Stemming := { voor := 0, uitgebracht := 10, vertegenwoordigd := 10, geplaatst := 100 }; let t : Uitkeringstoets := { stand := ⟨0, 0, 0⟩ }
    f.intrekkingMag .verkrijger c 500 i = true ∧ f.intrekkingMag .verkrijger c 499 i = false ∧ f.intrekkingMag .verkrijger c 500 { i with ingetrokken := [(1, 30, 300), (8, 20, 200)] } = false ∧
    { f with partijen := [p 1 [8, 1], p 2 [9]] }.intrekkingMag .verkrijger c 500 i = false ∧
    f.intrekkingMag .verkrijger c 500 { i with bijAkte := false } = false ∧ { f with partijen := [p 1 [8], p 2 [9, 1, 2]] }.intrekkingMag .verkrijger c 500 { i with inKapitaalVan := 2 } = false ∧
    { f with verkrijger := .nieuw 3 .beslotenVennootschap }.intrekkingMag .verkrijger ⟨[], [b 3 1]⟩ 500 { bijAkte := true, inKapitaalVan := 3, ingetrokken := [(1, 30, 300)] } = false ∧
    Verminderingsbesluit.geldig { wijze := .eigenAandelenIntrekken, stemming := tegen } = false ∧ ({ aangekondigd := some d } : Verminderingsverzet).vanKracht d = false ∧
    VerminderingBv.geldig { wijze := .eigenAandelenIntrekken, stemming := tegen } t = false ∧ art2_216_werkt .algemeneVergadering none 500 t false = false := by decide +kernel

/-- **Wie 30 aandelen van samen 300 euro heeft, kan er geen 31 laten intrekken, en ook niet voor 301 euro.** Dat helpt ook niet door de intrekking in twee regels te schrijven. Is niet opgegeven hoeveel aandelen zij heeft, dan kan
het niet. Van een andere fuserende vennootschap telt alleen wat die zelf heeft. -/
theorem art2_325_lid3_nietMeerDanZijHeeft : let f : Fusie := { partijen := [fusiePartij 1 .beslotenVennootschap [8, 1, 2], fusiePartij 2 .beslotenVennootschap [9]], verkrijger := .partij 1 }
    let b (houder : Nat) (aantal : Option Nat) (kapitaal : Nat) : Belang := { houder, van := 1, aantal, kapitaal }; let mag (l : List (Nat × Nat × Nat)) (een : Belang) := f.intrekkingMag .verkrijger ⟨[], [een, b 2 (some 5) 50]⟩ 10000 { bijAkte := true, inKapitaalVan := 1, ingetrokken := l }
    let een := b 1 (some 30) 300
    mag [(1, 30, 300)] een = true ∧ mag [(1, 31, 300)] een = false ∧ mag [(1, 30, 301)] een = false ∧ mag [(1, 20, 200), (1, 10, 100)] een = true ∧ mag [(1, 20, 200), (1, 11, 100)] een = false ∧
    mag [(1, 20, 200), (1, 10, 101)] een = false ∧ mag [(1, 30, 300), (2, 5, 50)] een = true ∧ mag [(2, 6, 50)] een = false ∧ mag [(1, 1, 1)] (b 1 none 300) = false ∧ mag [(1, 1, 1)] (b 1 (some 30) 0) = false := by decide

/-- **Geeft de moeder de aandelen, dan trekt zij haar eigen aandelen in, en de verkrijger niet.** -/
theorem art2_325_lid3_moeder : let f := fusieGroepsvoorbeeld; let g := Fusietoekenning.groepsmaatschappij (fusiePartij 5 .beslotenVennootschap [4, 5, 2]); let b (van houder : Nat) : Belang := { houder, van, aantal := some 30, kapitaal := 300 }; let c : Concern := ⟨[], [b 5 5, b 5 2, b 1 5]⟩
    let i : Titel7Intrekking := { bijAkte := true, inKapitaalVan := 5, ingetrokken := [(5, 30, 300), (2, 20, 200)] }
    f.intrekkingMag g c 500 i = true ∧ f.intrekkingMag g c 500 { bijAkte := true, inKapitaalVan := 1, ingetrokken := [(5, 30, 300)] } = false ∧ f.intrekkingMag .verkrijger c 500 i = false ∧
    f.intrekkingMag .verkrijger c 500 { bijAkte := true, inKapitaalVan := 1, ingetrokken := [(5, 30, 300)] } = false := by decide

/-- **Heeft de verkrijger al aandelen in de bv die verdwijnt, dan vervallen die gewoon.** Ook als een stroman ze voor haar houdt, of als zij ze voor een ander houdt. Aandelen die aan een bank
zijn verpand, zijn nog van de houder. Een groepsmaatschappij telt alleen mee als zij de aandelen toekent. -/
theorem art2_325_lid4_eigen (b : Bool) : let f := fusieGroepsvoorbeeld; let p := f.vennootschappen .verkrijger
    titel7AandeelVervalt p 1 .eigenRekening = true ∧ titel7AandeelVervalt p 2 .eigenRekening = true ∧ titel7AandeelVervalt p 9 .eigenRekening = false ∧ titel7AandeelVervalt p 9 (.voorRekeningVan 1 b) = true ∧
    titel7AandeelVervalt p 1 (.voorRekeningVan 9 b) = true ∧ titel7AandeelVervalt p 9 (.verpand 1 (if b then .stemrecht else .geen) b b) = false ∧ titel7AandeelVervalt p 5 .eigenRekening = false ∧
    titel7AandeelVervalt (f.vennootschappen (fusieMoeder .naamlozeVennootschap)) 5 .eigenRekening = true := by cases b <;> decide

/-! ## Stemrechtloze en winstrechtloze aandelen (art. 2:326 onder d–f en 2:330a lid 1) -/

/-- Art. 2:330a lid 1: wie deze aandelen heeft, kan schadeloosstelling vragen: de vennootschap die de aandelen toekent, is "geen besloten vennootschap", en het gaat om "houders van winstrechtloze
aandelen die tegen het voorstel tot fusie hebben gestemd en houders van stemrechtloze aandelen". -/
@[artikel "2:330a" 1]
def Titel7Aandeelsoort.kanUittreden (s : Titel7Aandeelsoort) (toekenner : Rechtsvorm) (stemdeTegen : Bool) : Bool := toekenner != .beslotenVennootschap && match s with
  | .gewoon => false
  | .winstrechtloos => stemdeTegen
  | .stemrechtloos => true

/-- De soort van de aandelen in dit belang. Dat volgt uit het belang zelf: een aandeel zonder stemrecht is nooit ook winstrechtloos (art. 2:228 lid 5, laatste zin). -/
@[artikel "2:326", artikel "2:228" 5, artikel "2:216" 7]
def Belang.titel7Soort (b : Belang) : Titel7Aandeelsoort := if b.stemrecht == .statutairStemloosBv then .stemrechtloos else if b.winstrechtloos then .winstrechtloos else .gewoon

/-- Hoe het bedrag van de schadeloosstelling tot stand kwam. Wat niet is opgegeven, is er niet. -/
@[artikel "2:330a" 2]
structure Titel7Waardebepaling where
  /-- "een of meer onafhankelijke deskundigen": per deskundige of hij onafhankelijk is. Leeg: er zijn er geen benoemd. -/
  onafhankelijk : List Bool := []
  /-- Zij brachten schriftelijk bericht uit. Waar het ligt, staat bij de neergelegde stukken (`Titel7Stuk.deskundigenbericht`). -/
  schriftelijkBericht : Bool := false
  /-- Statuten of een overeenkomst hebben eigen bepalingen over de waarde, en de deskundigen hielden zich daaraan. `none`: die bepalingen zijn er niet. -/
  eigenBepalingenGevolgd : Option Bool
  /-- Het bedrag per aandeel volgens de deskundigen. -/
  bedragDeskundigen : Option Nat := none
  /-- Het bedrag per aandeel dat volgt uit "een duidelijke maatstaf" in statuten of overeenkomst. -/
  maatstaf : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 2:330a lid 2: het bedrag per aandeel. Deskundigen kunnen "achterwege blijven" als er een duidelijke maatstaf is. `none`: er is nog geen goed vastgesteld bedrag. -/
@[artikel "2:330a" 2]
def Titel7Waardebepaling.bedrag (w : Titel7Waardebepaling) : Option Nat :=
  if w.onafhankelijk.isEmpty then w.maatstaf
  else if w.onafhankelijk.all id && w.schriftelijkBericht && w.eigenBepalingenGevolgd.getD true then w.bedragDeskundigen else none

/-- Voor voorbeelden: één onafhankelijke deskundige, met een schriftelijk bericht. -/
def fusieDeskundigen (bedrag : Nat) : Titel7Waardebepaling := { onafhankelijk := [true], schriftelijkBericht := true, eigenBepalingenGevolgd := none, bedragDeskundigen := some bedrag }

/-- Wat over aandelen van één soort en aanduiding is bepaald. Hoeveel het er zijn en wie ze heeft, staat hier niet: dat volgt uit de belangen (`Fusie.uittreedgroepen`). -/
@[artikel "2:326"]
structure Titel7Aandelengroep where
  vennootschap : Nat
  soort : Titel7Aandeelsoort
  aanduiding : String := ""
  /-- De ruilverhouding: zoveel nieuwe aandelen voor zoveel oude. `none`: niet opgegeven. -/
  ruil : Option (Nat × Nat) := none
  /-- Het nominale bedrag van één nieuw aandeel. `none`: niet opgegeven. -/
  nominaalNieuw : Option Nat := none
  /-- Hoe de schadeloosstelling voor een aandeel is bepaald. `none`: niet. -/
  waarde : Option Titel7Waardebepaling := none
  deriving DecidableEq, Repr

/-- Art. 2:326 onder a: de ruilverhouding, als zij is opgegeven. Nul nieuwe aandelen, of nieuwe voor nul oude, is geen verhouding. -/
@[artikel "2:326"]
def Titel7Aandelengroep.verhouding (g : Titel7Aandelengroep) : Option (Nat × Nat) := g.ruil.filter fun (nieuw, oud) => decide (0 < nieuw) && decide (0 < oud)

/-- Deze aandelen horen bij deze groep: dezelfde vennootschap, soort en aanduiding. -/
@[artikel "2:326", artikel "2:330a" 2]
def Titel7Aandelengroep.van (g : Titel7Aandelengroep) (b : Belang) : Bool := g.vennootschap == b.van && g.soort == b.titel7Soort && g.aanduiding == b.aanduiding

/-- Wat voor deze aandelen is bepaald. Staat het er niet, of staan er twee verschillende opgaven, dan is er niets bepaald. -/
@[artikel "2:326", artikel "2:330a" 2]
def titel7GroepVan (groepen : List Titel7Aandelengroep) (b : Belang) : Option Titel7Aandelengroep := match (groepen.filter (·.van b)).eraseDups with
  | [g] => some g
  | _ => none

/-- Van elke houder per vennootschap, soort en aanduiding één belang: het eerste. Zo telt niemand dubbel. -/
@[artikel "2:330a" 1, artikel "2:330a" 3]
def titel7PerHouder (bs : List Belang) : List Belang :=
  (bs.map fun b => (b.houder, b.van, b.titel7Soort, b.aanduiding)).eraseDups.filterMap fun (h, v, s, d) => bs.find? fun b => b.houder == h && b.van == v && b.titel7Soort == s && b.aanduiding == d

/-- Aandelen van één soort en aanduiding waarvoor schadeloosstelling kan worden gevraagd, geteld. -/
@[artikel "2:326", artikel "2:330a" 1]
structure Titel7Uittreedgroep where
  vennootschap : Nat
  soort : Titel7Aandeelsoort
  aanduiding : String
  /-- Hoeveel aandelen het zijn. `none`: van een houder is dat niet opgegeven. -/
  aantal : Option Nat
  /-- Onder e: "de hoogte van de schadeloosstelling voor een aandeel". `none`: niet goed vastgesteld (art. 2:330a lid 2). -/
  perAandeel : Option Nat
  deriving DecidableEq, Repr

/-- De aandelen in verdwijnende vennootschappen waarvoor iemand schadeloosstelling kan vragen, als hij zo nodig ook tegenstemt. Alleen een bv heeft stemrechtloze en winstrechtloze aandelen (art. 2:216 lid 7 en 2:228 lid 5). Aandelen van
of voor een fuserende vennootschap vervallen al door art. 2:325 lid 4; daarvoor is er niets schadeloos te stellen. Is de verkrijger een vennootschap in een andere lidstaat, dan geldt art. 2:330a niet
(art. 2:333h lid 1). -/
@[artikel "2:333h" 1, artikel "2:330a" 1, artikel "2:333a" 3, artikel "2:325" 4]
def Fusie.uittreedbaar (f : Fusie) (t : Fusietoekenning) (c : Concern) : List Belang := (f.alleBezit c).filter fun b =>
  !f.naarAndereLidstaat && f.verdwijnend.any (fun p => p.nummer == b.van && p.vorm == .beslotenVennootschap) && !f.belangVervaltDoor325 t b && (f.toekennersvorm t).any (b.titel7Soort.kanUittreden · true)

/-- **Is niet bekend wat voor vennootschap de aandelen toekent, dan is er niemand van wie vaststaat dat hij eruit kan stappen.** Art. 2:330a lid 1 vraagt dat zij "geen besloten vennootschap" is. Hier verkrijgt rechtspersoon 7, die geen partij is; zo'n fusie is ook niet toegestaan. -/
theorem art2_330a_lid1_toekennerOnbekend : let f (n : Nat) : Fusie := { partijen := [fusiePartij 1 .naamlozeVennootschap [8], fusiePartij 2 .beslotenVennootschap [9]], verkrijger := .partij n }; let b : Belang := { houder := 9, van := 2, stemrecht := .statutairStemloosBv }
    (f 7).toekennersvorm .verkrijger = none ∧ (f 7).toegestaan = false ∧ (f 7).uittreedbaar .verkrijger ⟨[], [b]⟩ = [] ∧ (f 1).uittreedbaar .verkrijger ⟨[], [b]⟩ = [b] := by decide

/-- Art. 2:326 onder e en f en 2:330a lid 1 en 2: die aandelen per vennootschap, soort en aanduiding. -/
@[artikel "2:326", artikel "2:330a" 1, artikel "2:330a" 2]
def Fusie.uittreedgroepen (f : Fusie) (t : Fusietoekenning) (c : Concern) (groepen : List Titel7Aandelengroep) : List Titel7Uittreedgroep :=
  let sleutel (b : Belang) := (b.van, b.titel7Soort, b.aanduiding); let bs := f.uittreedbaar t c
  (bs.map sleutel).eraseDups.map fun k => let van := bs.filter (sleutel · == k)
    { vennootschap := k.1, soort := k.2.1, aanduiding := k.2.2, aantal := titel7AantalVan van, perAandeel := ((van.head?.bind (titel7GroepVan groepen)).bind (·.waarde)).bind (·.bedrag) }

/-- Art. 2:326 onder f: "het totaal bedrag waarvoor ten hoogste … schadeloosstelling kan worden verzocht": alsof iedereen die kan, ook tegenstemt en het vraagt. `none`: een aantal of bedrag ontbreekt. -/
@[artikel "2:326", artikel "2:328" 1]
def titel7SchadeloosstellingHoogstens (groepen : List Titel7Uittreedgroep) : Option Nat :=
  groepen.foldr (fun g n => g.aantal.bind fun a => g.perAandeel.bind fun p => n.map (a * p + ·)) (some 0)

/-- Aandelen in vennootschap 2 waarvan de schadeloosstelling uit een maatstaf in de statuten volgt. -/
def fusieAandelengroep (soort : Titel7Aandeelsoort) (perAandeel : Nat) (aanduiding : String := "") : Titel7Aandelengroep := { vennootschap := 2, soort, aanduiding, waarde := some { eigenBepalingenGevolgd := none, maatstaf := some perAandeel } }

/-- Aandelen van persoon `houder` in vennootschap 2. -/
def fusieAandelen (houder : Nat) (soort : Titel7Aandeelsoort) (aantal : Nat) (aanduiding : String := "") : Belang :=
  { houder, van := 2, aantal := some aantal, kapitaal := aantal, aanduiding, stemrecht := if soort == .stemrechtloos then .statutairStemloosBv else .stemgerechtigd, winstrechtloos := soort == .winstrechtloos }

/-- **Gaat een bv op in een nv, dan kan wie geen stem heeft eruit stappen, en wie geen winst krijgt alleen als hij tegenstemde.** Een gewone aandeelhouder kan dat niet, en als de verkrijger een
bv is niemand: daar bestaan zulke aandelen ook. Het plafond telt iedereen mee die nog zou kunnen. -/
theorem art2_330a_lid1_wie (s : Titel7Aandeelsoort) (tegen : Bool) : let nv := Rechtsvorm.naamlozeVennootschap; let g := fusieAandelengroep; let a := fusieAandelen
    let f (v : Rechtsvorm) : Fusie := { partijen := [fusiePartij 1 v [8], fusiePartij 2 .beslotenVennootschap [9, 7]], verkrijger := .partij 1 }
    let hoogstens (v : Rechtsvorm) (bs : List Belang) := titel7SchadeloosstellingHoogstens ((f v).uittreedgroepen .verkrijger ⟨[], bs⟩ [g .stemrechtloos 50, g .winstrechtloos 5, g .gewoon 80])
    Titel7Aandeelsoort.stemrechtloos.kanUittreden nv tegen = true ∧ Titel7Aandeelsoort.winstrechtloos.kanUittreden nv tegen = tegen ∧ Titel7Aandeelsoort.gewoon.kanUittreden nv tegen = false ∧
    s.kanUittreden .beslotenVennootschap tegen = false ∧ (a 9 s 1).titel7Soort = s ∧
    hoogstens nv [a 9 .stemrechtloos 10, a 7 .winstrechtloos 20, a 9 .gewoon 100] = some 600 ∧ hoogstens nv [a 9 .stemrechtloos 10, a 7 .stemrechtloos 2] = some 600 ∧
    hoogstens .beslotenVennootschap [a 9 .stemrechtloos 10] = some 0 ∧ hoogstens nv [{ a 9 .stemrechtloos 10 with aantal := none }] = none := by
  cases s <;> cases tegen <;> decide

/-- **Wie de stemloze aandelen heeft en hoeveel het er zijn, staat op één plek: bij de houder.** De opgave bij de groep zegt alleen wat een aandeel waard is, en kan dat aantal niet tegenspreken. Zijn er aandelen A en B, dan heeft elk zijn
eigen bedrag. Ontbreekt dat van B, dan geldt niet stil dat van A, en twee verschillende opgaven voor A tellen niet. Een lege waardebepaling is geen bedrag van nul. -/
theorem art2_326_eenBron : let f : Fusie := { partijen := [fusiePartij 1 .naamlozeVennootschap [8], fusiePartij 2 .beslotenVennootschap [9, 7]], verkrijger := .partij 1 }; let s := Titel7Aandeelsoort.stemrechtloos; let g (n : Nat) (aanduiding : String) := fusieAandelengroep s n aanduiding
    let na (bs : List Belang) (gs : List Titel7Aandelengroep) := (f.uittreedgroepen .verkrijger ⟨[], bs⟩ gs).map fun u => (u.aanduiding, u.aantal, u.perAandeel); let ab := [fusieAandelen 9 s 10 "A", fusieAandelen 7 s 4 "B", fusieAandelen 7 s 1 "A"]
    na ab [g 50 "A", g 80 "B"] = [("A", some 11, some 50), ("B", some 4, some 80)] ∧ na ab [g 50 "A"] = [("A", some 11, some 50), ("B", some 4, none)] ∧ na [fusieAandelen 9 s 10 "A"] [g 50 "A", g 60 "A"] = [("A", some 10, none)] ∧
    na [] [g 50 ""] = [] ∧ na [fusieAandelen 9 .gewoon 10] [g 50 ""] = [] ∧ na [fusieAandelen 9 s 10] [{ vennootschap := 2, soort := s, waarde := some { eigenBepalingenGevolgd := none } }] = [("", some 10, none)] ∧
    na [fusieAandelen 9 s 10] [{ vennootschap := 3, soort := s, waarde := some (fusieDeskundigen 50) }] = [("", some 10, none)] := by decide

/-! ## Het voorstel (art. 2:326) -/

/-- Wat een voorstel over de aandelen vermeldt (art. 2:326 en 2:334y), en over een groepsmaatschappij die ze toekent (art. 2:312 lid 2 onder b en e en lid 4 met 2:333a lid 3). -/
@[artikel "2:326", artikel "2:333a" 3]
inductive Titel7Aandelenvermelding where
  /-- a: "de ruilverhouding van de aandelen". -/
  | ruilverhouding
  /-- a: "eventueel de omvang van de betalingen krachtens de ruilverhouding". -/
  | betalingen (omvang : Nat)
  /-- b: "met ingang van welk tijdstip … de aandeelhouders … zullen delen in de winst" van deze vennootschap. -/
  | winstVanaf (vennootschap : Nat)
  /-- b: "en in welke mate". -/
  | winstMate (vennootschap : Nat)
  /-- c: "hoeveel aandelen eventueel zullen worden ingetrokken". -/
  | intrekking (aantal : Nat)
  /-- d: "de gevolgen … voor de houders van stemrechtloze of winstrechtloze aandelen". -/
  | gevolgenStemOfWinstrechtloos
  /-- e: "de hoogte van de schadeloosstelling voor een aandeel", per vennootschap, soort en aanduiding. `none`: dat bedrag staat nog niet vast. -/
  | schadeloosstelling (vennootschap : Nat) (soort : Titel7Aandeelsoort) (aanduiding : String) (perAandeel : Option Nat)
  /-- f: "het totaal bedrag waarvoor ten hoogste … schadeloosstelling kan worden verzocht". -/
  | schadeloosstellingHoogstens (bedrag : Option Nat)
  /-- Art. 2:312 lid 2 onder b: de statuten van de groepsmaatschappij, nu en na de fusie. -/
  | statutenNu (vennootschap : Nat)
  | statutenNaFusie (vennootschap : Nat)
  /-- Art. 2:312 lid 2 onder e: het bestuur en de raad van commissarissen van de groepsmaatschappij na de fusie. -/
  | bestuurNaFusie (vennootschap : Nat)
  | raadNaFusie (vennootschap : Nat)
  /-- Art. 2:312 lid 4, tweede zin: de invloed op haar goodwill en haar uitkeerbare reserves. -/
  | goodwill (vennootschap : Nat)
  | uitkeerbareReserves (vennootschap : Nat)
  deriving DecidableEq, Repr

/-- Feiten over de aandelen: wat iemand krijgt, wat wordt ingetrokken en wat een aandeel waard is. Het voorstel vermeldt ze, en de accountant en art. 2:325 rekenen ermee. -/
@[artikel "2:326", artikel "2:325" 2]
structure Titel7Aandelenfeiten where
  /-- Geld en schuldvorderingen krachtens de ruilverhouding. -/
  geld : Nat
  schuldvorderingen : Nat
  /-- Het nominale bedrag van de toegekende aandelen als niemand schadeloosstelling vraagt. `none`: niet opgegeven. Wat er na de verzoeken echt wordt toegekend, zegt `Fusie.toegekend`. -/
  nominaalToegekend : Option Nat
  /-- Het deel daarvan dat nog moet worden gestort. De rest is het "nominaal gestorte bedrag" (art. 2:328 lid 1). -/
  nogTeStorten : Nat
  /-- De intrekking van art. 2:325 lid 3, als die er is. -/
  intrekking : Option Titel7Intrekking
  /-- De prijzen waarvan de ruilverhouding afhangt (art. 2:325 lid 1). -/
  koersen : List Titel7Koersafspraak
  /-- De ruilverhouding en de schadeloosstelling per soort en aanduiding. -/
  groepen : List Titel7Aandelengroep
  /-- Een groepsmaatschappij die aandelen toekent, zal na de fusie een raad van commissarissen hebben. -/
  raadGroepNaFusie : Bool
  deriving DecidableEq, Repr

/-- Voor voorbeelden: geen betalingen, geen intrekking, geen koersafspraak, en niet opgegeven hoeveel er wordt toegekend. -/
def fusieAandelenKaal : Titel7Aandelenfeiten :=
  { geld := 0, schuldvorderingen := 0, nominaalToegekend := none, nogTeStorten := 0, intrekking := none, koersen := [], groepen := [], raadGroepNaFusie := false }

/-- Art. 2:326 onder a: "de omvang van de betalingen krachtens de ruilverhouding". -/
@[artikel "2:326", artikel "2:325" 2]
def Titel7Aandelenfeiten.betalingen (a : Titel7Aandelenfeiten) : Nat := a.geld + a.schuldvorderingen

/-- Art. 2:326 onder c: "hoeveel aandelen eventueel zullen worden ingetrokken met toepassing van artikel 325 lid 3". -/
@[artikel "2:326"]
def Titel7Aandelenfeiten.ingetrokken (a : Titel7Aandelenfeiten) : Nat := ((a.intrekking.toList.flatMap (·.ingetrokken)).map (·.2.1)).sum

/-- Alle aandelen van dezelfde houder in dezelfde vennootschap, van dezelfde soort en aanduiding als `b`, zonder wat door art. 2:325 lid 4 vervalt: wat hij voor de verkrijger houdt, telt niet mee voor de ruilverhouding en vraagt geen
schadeloosstelling. Wat hij voor een ander houdt die niet meefuseert, telt wel mee: hij is daarvan de aandeelhouder. -/
@[artikel "2:311" 2, artikel "2:330a" 3, artikel "2:325" 4]
def Fusie.zelfdeAandelen (f : Fusie) (t : Fusietoekenning) (c : Concern) (b : Belang) : List Belang :=
  (f.alleBezit c).filter fun x => !f.belangVervaltDoor325 t x && x.houder == b.houder && x.van == b.van && x.titel7Soort == b.titel7Soort && x.aanduiding == b.aanduiding

/-- Art. 2:311 lid 2: dit belang, met wat ervan over is als er `vervallen` aandelen wegvallen: "De aandelen waarop het verzoek betrekking heeft, vervallen" (art. 2:330a lid 3), en andere niet. De rest gaat met de
ruilverhouding mee. Is het aantal of de ruilverhouding niet opgegeven, dan telt hij als iemand die genoeg heeft voor een aandeel. -/
@[artikel "2:311" 2, artikel "2:330a" 3]
def Fusie.fusiebelang (f : Fusie) (t : Fusietoekenning) (c : Concern) (groepen : List Titel7Aandelengroep) (vervallen : Belang → Nat) (b : Belang) : Fusiebelang :=
  let aantal := titel7AantalVan (f.zelfdeAandelen t c b); let weg := vervallen b
  { inRechtspersoon := b.van, houder := b.houder, houding := b.houding
    aandelen := aantal.bind fun n => ((titel7GroepVan groepen b).bind (·.verhouding)).map fun (nieuw, oud) => (n - weg, nieuw, oud)
    uitkomst := f.uitkomst t c (decide (0 < weg) && aantal.any (· ≤ weg)) }

/-- **Wie geen schadeloosstelling vroeg, verliest daardoor ook niets.** Vervalt er geen enkel aandeel, dan is het belang niet door art. 2:330a vervallen, ook niet als er nul aandelen zijn opgegeven. Vervallen ze alle drie, dan wel; bij twee van de drie gaat het derde met de
ruilverhouding mee. -/
theorem art2_330a_lid3_nietsGevraagd : let na (aantal weg : Nat) := let b := fusieAandelen 9 .stemrechtloos aantal
      let x := fusieVoorbeeld.fusiebelang .verkrijger ⟨[], [b]⟩ [{ vennootschap := 2, soort := .stemrechtloos, ruil := some (1, 1) }] (fun _ => weg) b; (x.uitkomst.vervaltDoor330a, x.aandelen)
    na 0 0 = (false, some (0, 1, 1)) ∧ na 3 0 = (false, some (3, 1, 1)) ∧ na 3 2 = (false, some (1, 1, 1)) ∧ na 3 3 = (true, some (0, 1, 1)) := by decide

/-- Art. 2:311 lid 2: geen enkele houder in een verdwijnende partij wordt aandeelhouder (`Fusie.opvolging`): de verkrijger heeft alles al, alles is van één persoon en niemand krijgt iets, het aandeel is van of voor een fuserende
vennootschap, de houder vroeg schadeloosstelling, of hij heeft te weinig voor één aandeel. `vervallen`: hoeveel van deze aandelen vervallen door art. 2:330a lid 3. Wie de houders zijn, moet bekend zijn. -/
@[artikel "2:311" 2, artikel "2:333" 2, artikel "2:325" 4]
def Fusie.niemandKrijgtAandelen (f : Fusie) (t : Fusietoekenning) (c : Concern) (groepen : List Titel7Aandelengroep) (vervallen : Belang → Nat) : Bool :=
  f.verdwijnend.all (!·.houders.isEmpty) && (f.alleBezit c).all fun b => !f.verdwijnend.any (·.nummer == b.van) || f.opvolging (f.fusiebelang t c groepen vervallen b) == .niets

/-- Art. 2:330a lid 3 (en over de grens art. 2:333h lid 2) met 2:325 lid 2 en 3: het nominale bedrag van de nieuwe aandelen die niet worden toegekend omdat oude aandelen door een verzoek om schadeloosstelling vervallen. Per houder: de nieuwe aandelen waarop hij met al zijn
aandelen recht had, min die voor wat hij overhoudt. `none`: van aandelen die vervallen is het aantal, de ruilverhouding of het nominale bedrag van een nieuw aandeel niet bekend. -/
@[artikel "2:330a" 3, artikel "2:325" 2, artikel "2:325" 3]
def Fusie.nietToegekendDoor330a (f : Fusie) (t : Fusietoekenning) (c : Concern) (groepen : List Titel7Aandelengroep) (vervallen : Belang → Nat) : Option Nat :=
  (titel7PerHouder ((f.alleBezit c).filter fun b => f.verdwijnend.any (·.nummer == b.van) && !f.belangVervaltDoor325 t b && decide (0 < vervallen b))).foldr (fun b som => (titel7GroepVan groepen b).bind fun g => g.verhouding.bind fun (nieuw, oud) =>
    g.nominaalNieuw.bind fun nominaal => (titel7AantalVan (f.zelfdeAandelen t c b)).bind fun heeft => som.map ((heeft * nieuw / oud - (heeft - vervallen b) * nieuw / oud) * nominaal + ·)) (some 0)

/-- Art. 2:325 lid 2 en 3 en 2:328 lid 1: het nominale bedrag van "de toegekende aandelen". Wordt niemand aandeelhouder (`Fusie.niemandKrijgtAandelen`), dan is dat nul, wat er ook is opgegeven. Anders is het de opgave, min de nieuwe aandelen die
er door een verzoek om schadeloosstelling niet komen. `none`: niet opgegeven, of niet te berekenen. -/
@[artikel "2:325" 2, artikel "2:325" 3, artikel "2:328" 1, artikel "2:333" 2]
def Fusie.toegekend (f : Fusie) (t : Fusietoekenning) (c : Concern) (a : Titel7Aandelenfeiten) (vervallen : Belang → Nat) : Option Nat :=
  if t == .geen || f.niemandKrijgtAandelen t c a.groepen vervallen then some 0
  else a.nominaalToegekend.bind fun opgave => (f.nietToegekendDoor330a t c a.groepen vervallen).map (opgave - ·)

/-- Art. 2:311 lid 2 en 2:333 lid 2: wie aandelen moet krijgen, krijgt ze. Er worden aandelen toegekend, of niemand heeft er recht op. Wie dat is, volgt uit de houders; het maakt niet uit of de akte zegt dat niemand iets krijgt of dat de
verkrijger er voor nul euro toekent. Een nieuwe vennootschap kan niet zonder aandeelhouder. -/
@[artikel "2:311" 2, artikel "2:333" 2]
def Fusie.toekenningMag (f : Fusie) (t : Fusietoekenning) (c : Concern) (a : Titel7Aandelenfeiten) (vervallen : Belang → Nat) : Bool :=
  (f.toegekend t c a vervallen).any (0 < ·) || (f.verkrijger.bestaat && f.niemandKrijgtAandelen t c a.groepen vervallen)

/-- Art. 2:325 lid 1–3: de koersafspraken, de bijbetaling en de intrekking mogen. Is niet opgegeven hoeveel er wordt toegekend, dan kan er niets worden bijbetaald of ingetrokken. -/
@[artikel "2:325" 1, artikel "2:325" 2, artikel "2:325" 3]
def Fusie.ruilMag (f : Fusie) (t : Fusietoekenning) (c : Concern) (a : Titel7Aandelenfeiten) (vervallen : Belang → Nat) (genoteerd : Nat → Notering × Notering) (vanKracht : Dag) : Bool :=
  let toegekend := f.toegekend t c a vervallen
  a.koersen.all (f.koersafspraakMag t · genoteerd vanKracht) && (a.betalingen == 0 || toegekend.any (titel7BijbetalingMag a.geld a.schuldvorderingen ·)) &&
    a.intrekking.all fun i => toegekend.any (f.intrekkingMag t c · i)

/-- **Komen er geen aandelen bij, dan kan de verkrijger er ook geen intrekken en niets bijbetalen.** Kent zij 10.000 euro aan aandelen toe, dan mag zij tot dat bedrag intrekken en 1.000 euro bijbetalen. Bij een
volle dochter, of als alles van één persoon is en niemand aandelen krijgt, is het nul. Is het bedrag niet opgegeven, dan mag het ook niet. -/
theorem art2_325_lid2_3_zonderToekenning : let p (n : Nat) (h : List Nat) : Fusiepartij := fusiePartij n .beslotenVennootschap h; let f (h : Nat) : Fusie := { partijen := [p 1 [9, 1], p 2 [h]], verkrijger := .partij 1 }; let k := fusieAandelenKaal
    let i (bedrag : Nat) : Titel7Aandelenfeiten := { k with nominaalToegekend := some 10000, intrekking := some { bijAkte := true, inKapitaalVan := 1, ingetrokken := [(1, 10, bedrag)] } }; let b (geld vordering : Nat) : Titel7Aandelenfeiten := { k with nominaalToegekend := some 10000, geld, schuldvorderingen := vordering }
    let mag (h : Nat) (t : Fusietoekenning) (a : Titel7Aandelenfeiten) := (f h).ruilMag t ⟨[], [{ houder := 1, van := 1, aantal := some 10, kapitaal := 20000 }]⟩ a (fun _ => 0) (fun _ => (.geen, .geen)) 10
    mag 9 .verkrijger (i 10000) = true ∧ mag 9 .verkrijger (i 10001) = false ∧ mag 9 .geen (i 1) = false ∧ mag 1 .verkrijger (i 1) = false ∧ mag 9 .geen k = true ∧ mag 1 .verkrijger k = true ∧ mag 9 .verkrijger k = true ∧
    mag 9 .verkrijger (b 600 400) = true ∧ mag 9 .verkrijger (b 600 401) = false ∧ mag 9 .geen (b 1 0) = false ∧ mag 1 .verkrijger (b 0 1) = false ∧ mag 9 .verkrijger { b 1 0 with nominaalToegekend := none } = false ∧
    mag 9 .verkrijger { i 1 with nominaalToegekend := none } = false ∧
    mag 9 .verkrijger { k with koersen := [{ vennootschap := 2, van := .aandelen, markt := .gereglementeerdeMarkt, tijdstippen := [1], inVoorstelBepaald := true }] } = false := by decide +kernel

/-- **Vraagt iemand geld voor 10 van de 100 oude aandelen, dan komen er 90 nieuwe in plaats van 100**, bij één op één en 1 euro per aandeel. Dan mag er nog 9 euro worden bijbetaald en voor 90 euro worden ingetrokken. Bij twee nieuwe voor elk oud zijn het
er 80. Bij één nieuw voor drie oude had hij met 10 oude recht op 3 nieuwe: met 9 over nog steeds, met 8 over op 2. Twee regels van dezelfde houder tellen niet dubbel. Is niet bekend hoeveel nieuwe aandelen of euro's dat zijn, dan is ook het nieuwe totaal
niet bekend; vervalt er niets, dan maakt dat niet uit. Ook één vervallen aandeel telt, en een nieuw aandeel voor nul oude is geen ruilverhouding. Dat er nog een bv
verdwijnt, verandert niets aan het aantal. -/
theorem art2_325_lid2_3_deelVervalt : let s := Titel7Aandeelsoort.stemrechtloos; let f : Fusie := { partijen := [fusiePartij 1 .naamlozeVennootschap [8, 1], fusiePartij 2 .beslotenVennootschap [9, 7]], verkrijger := .partij 1 }
    let bezit (bs : List Belang) : Concern := ⟨[], { houder := 1, van := 1, aantal := some 200, kapitaal := 200 } :: fusieAandelen 7 .gewoon 90 :: bs⟩; let tien := bezit [fusieAandelen 9 s 10]; let weg (n : Nat) (b : Belang) := if b.houder == 9 then n else 0
    let a (ruil : Option (Nat × Nat)) (per : Option Nat) : Titel7Aandelenfeiten := { fusieAandelenKaal with nominaalToegekend := some 100, groepen := [{ vennootschap := 2, soort := s, ruil, nominaalNieuw := per }] }; let een := a (some (1, 1)) (some 1)
    let na (a : Titel7Aandelenfeiten) (n : Nat) := f.toegekend .verkrijger tien a (weg n); let mag (a : Titel7Aandelenfeiten) (n : Nat) := f.ruilMag .verkrijger tien a (weg n) (fun _ => (.geen, .geen)) 10
    let trekIn (n : Nat) : Titel7Aandelenfeiten := { een with intrekking := some { bijAkte := true, inKapitaalVan := 1, ingetrokken := [(1, n, n)] } }
    na een 10 = some 90 ∧ na een 4 = some 96 ∧ na een 0 = some 100 ∧ na (a (some (2, 1)) (some 1)) 10 = some 80 ∧ na (a (some (1, 1)) (some 5)) 10 = some 50 ∧ na (a (some (1, 3)) (some 1)) 1 = some 100 ∧ na (a (some (1, 3)) (some 1)) 2 = some 99 ∧
    na een 1 = some 99 ∧ na (a (some (1, 0)) (some 1)) 10 = none ∧ na (a none (some 1)) 10 = none ∧ na (a (some (1, 1)) none) 10 = none ∧ na (a none none) 0 = some 100 ∧ f.toegekend .verkrijger (bezit [fusieAandelen 9 s 4, fusieAandelen 9 s 6]) een (weg 10) = some 90 ∧ { f with partijen := f.partijen ++ [fusiePartij 3 .beslotenVennootschap [6]] }.toegekend .verkrijger tien een (weg 10) = some 90 ∧
    mag { een with geld := 9 } 10 = true ∧ mag { een with geld := 10 } 10 = false ∧ mag { een with geld := 10 } 0 = true ∧ mag (trekIn 90) 10 = true ∧ mag (trekIn 91) 10 = false ∧ mag (trekIn 91) 0 = true := by decide +kernel

/-- **Verdwijnt met de dochter ook een kleindochter, dan komen er geen aandelen bij**, al heeft de verkrijger de kleindochter alleen via de dochter. Dat is ook zo als een stroman een deel voor haar houdt. Dan mag er dus ook niets worden
bijbetaald, wat er ook als toegekend is opgegeven. Heeft een buitenstaander één aandeel, dan telt het opgegeven bedrag weer. Dat is ook zo als van een van de
twee verdwijnende bv's niet bekend is wie haar aandeelhouders zijn: dan staat niet vast dat niemand iets krijgt. -/
theorem art2_325_lid2_4_kleindochter : let p (n : Nat) (h : List Nat) : Fusiepartij := fusiePartij n .beslotenVennootschap h; let a : Titel7Aandelenfeiten := { fusieAandelenKaal with nominaalToegekend := some 10000 }
    let t (ps : List Fusiepartij) (bs : List Belang) := ({ partijen := p 1 [8] :: ps, verkrijger := .partij 1 } : Fusie).toegekend .verkrijger ⟨[], bs⟩ a (fun _ => 0); let stroman : Belang := { houder := 6, van := 2, houding := .voorRekeningVan 1 false }
    t [p 2 [1]] [] = some 0 ∧ t [p 2 [1], p 3 [2]] [] = some 0 ∧ t [p 2 [1, 6]] [stroman] = some 0 ∧ t [p 2 [1, 6]] [] = some 10000 ∧ t [p 2 [1], p 3 [2, 9]] [] = some 10000 ∧ t [p 2 [1], p 3 []] [] = some 10000 := by decide

/-- **Wie niets toekent, zegt het of zegt het niet: dat maakt geen verschil.** Kent de verkrijger aandelen toe voor nul euro, of is het bedrag niet opgegeven, dan krijgt aandeelhouder 9 van een vreemde bv niets, en dat mag niet. Een
ruilverhouding van nul nieuwe aandelen helpt ook niet. Is alles van 9, dan kan het als de akte zegt dat er geen aandelen komen, maar niet bij een nieuwe bv: die zou geen aandeelhouder hebben. Ook als alle aandelen in de oude bv's
vervallen, kan een nieuwe bv niet zonder. -/
theorem art2_311_lid2_nulIsGeenToekenning : let bv := Rechtsvorm.beslotenVennootschap; let f (een : Nat) (v : Fusieverkrijger) : Fusie := { partijen := [fusiePartij 1 bv [een], fusiePartij 2 bv [9]], verkrijger := v }; let g := fusieAandelengroep .gewoon 1
    let mag (f : Fusie) (t : Fusietoekenning) (n : Option Nat) (gs : List Titel7Aandelengroep) := f.toekenningMag t ⟨[], [fusieAandelen 9 .gewoon 2]⟩ { fusieAandelenKaal with nominaalToegekend := n, groepen := gs } (fun _ => 0); let een := Fusieverkrijger.partij 1; let nieuw := Fusieverkrijger.nieuw 3 bv
    mag (f 8 een) .verkrijger (some 1) [] = true ∧ mag (f 8 een) .verkrijger (some 0) [] = false ∧ mag (f 8 een) .verkrijger none [] = false ∧ mag (f 8 een) .geen (some 1) [] = false ∧
    mag (f 8 een) .verkrijger (some 0) [{ g with ruil := some (0, 1) }] = false ∧ mag (f 8 een) .verkrijger (some 0) [{ g with ruil := some (1, 2) }] = false ∧ mag (f 8 een) .verkrijger (some 0) [{ g with ruil := some (1, 3) }] = true ∧
    mag (f 9 een) .geen none [] = true ∧ mag (f 9 een) .verkrijger (some 0) [] = false ∧ mag (f 9 nieuw) .geen none [] = false ∧ mag (f 9 nieuw) .verkrijger (some 1) [] = true ∧
    ({ partijen := [fusiePartij 1 bv [2], fusiePartij 2 bv [1]], verkrijger := nieuw } : Fusie).toekenningMag .geen ⟨[], []⟩ fusieAandelenKaal (fun _ => 0) = false := by decide

/-- Art. 2:326: de vermeldingen in dit geval. `winstBij`: de vennootschappen in wier winst de aandeelhouders gaan delen; `bijzonder`: er zijn stemrechtloze of winstrechtloze aandelen in een van de partijen; `uittreders`: de aandelen waarvoor
schadeloosstelling kan worden gevraagd. -/
@[artikel "2:326"]
def Titel7Aandelenfeiten.vermeldingen (a : Titel7Aandelenfeiten) (winstBij : List Nat) (bijzonder : Bool) (uittreders : List Titel7Uittreedgroep) : List Titel7Aandelenvermelding :=
  let als (b : Bool) (ms : List Titel7Aandelenvermelding) := if b then ms else []
  .ruilverhouding :: als (a.betalingen != 0) [.betalingen a.betalingen] ++ winstBij.flatMap (fun n => [.winstVanaf n, .winstMate n]) ++ als (a.ingetrokken != 0) [.intrekking a.ingetrokken] ++
    als bijzonder [.gevolgenStemOfWinstrechtloos] ++ uittreders.map (fun g => .schadeloosstelling g.vennootschap g.soort g.aanduiding g.perAandeel) ++
    als (!uittreders.isEmpty) [.schadeloosstellingHoogstens (titel7SchadeloosstellingHoogstens uittreders)]

/-- Art. 2:326 onder d: een van de fuserende vennootschappen heeft stemrechtloze of winstrechtloze aandelen. Dat kan alleen een bv zijn. -/
@[artikel "2:326", artikel "2:333a" 3]
def Fusie.bijzondereAandelen (f : Fusie) (t : Fusietoekenning) (c : Concern) : Bool := (f.concern t c).belangen.any fun b => (f.fuserend t).any (fun p => p.nummer == b.van && p.vorm == .beslotenVennootschap) && b.titel7Soort != .gewoon

/-- Art. 2:326, en 2:312 lid 2 onder b en e en lid 4, tweede zin, met 2:333a lid 3: wat dit voorstel over aandelen en over een groepsmaatschappij vermeldt. -/
@[artikel "2:326", artikel "2:312" 2, artikel "2:312" 4, artikel "2:333a" 3]
def Fusie.aandelenvermeldingen (f : Fusie) (t : Fusietoekenning) (c : Concern) (a : Titel7Aandelenfeiten) : List Titel7Aandelenvermelding :=
  (if f.afdeling3 t c .voorstel326 then a.vermeldingen (f.dragers t (.art 326 0 "b")) (f.bijzondereAandelen t c) (f.uittreedgroepen t c a.groepen) else []) ++
    ((f.groep t).map (·.nummer)).toList.flatMap fun g => [.statutenNu g, .statutenNaFusie g, .bestuurNaFusie g, .goodwill g, .uitkeerbareReserves g] ++ if a.raadGroepNaFusie then [.raadNaFusie g] else []

/-- **Een voorstel van twee gewone bv's noemt de ruilverhouding en vanaf wanneer en hoeveel winst de nieuwe aandeelhouders krijgen.** Gaat een bv met stemrechtloze aandelen op in een nv, dan
staat er ook per aandeel en in totaal bij wat uitstappen oplevert. Is de verkrijger een bv, dan horen die houders alleen wat de fusie voor hen betekent. Ook bij bijzondere aandelen in de bv die blijft, staat dat er. -/
theorem art2_326_vermeldingen : let g := fusieAandelengroep; let k := fusieAandelenKaal; let s := fusieAandelen
    let a : Titel7Aandelenfeiten := { k with geld := 30, schuldvorderingen := 10, intrekking := some { bijAkte := true, inKapitaalVan := 1, ingetrokken := [(1, 4, 40), (2, 3, 30)] }, groepen := [g .stemrechtloos 50, g .winstrechtloos 5] }
    let zegt (v : Rechtsvorm) (bs : List Belang) (a : Titel7Aandelenfeiten) := ({ partijen := [fusiePartij 1 v [8], fusiePartij 2 .beslotenVennootschap [9, 7]], verkrijger := .partij 1 } : Fusie).aandelenvermeldingen .verkrijger ⟨[], bs⟩ a
    let nv := Rechtsvorm.naamlozeVennootschap; let bv := Rechtsvorm.beslotenVennootschap; let alle := [s 9 .gewoon 100, s 9 .stemrechtloos 10, s 7 .winstrechtloos 20]
    zegt bv [] k = [.ruilverhouding, .winstVanaf 1, .winstMate 1] ∧
    zegt nv alle a = [.ruilverhouding, .betalingen 40, .winstVanaf 1, .winstMate 1, .intrekking 7, .gevolgenStemOfWinstrechtloos, .schadeloosstelling 2 .stemrechtloos "" (some 50),
      .schadeloosstelling 2 .winstrechtloos "" (some 5), .schadeloosstellingHoogstens (some 600)] ∧
    zegt bv alle a = [.ruilverhouding, .betalingen 40, .winstVanaf 1, .winstMate 1, .intrekking 7, .gevolgenStemOfWinstrechtloos] ∧
    zegt nv [s 9 .gewoon 100] k = [.ruilverhouding, .winstVanaf 1, .winstMate 1] ∧
    zegt bv [{ houder := 8, van := 1, winstrechtloos := true }] k = [.ruilverhouding, .winstVanaf 1, .winstMate 1, .gevolgenStemOfWinstrechtloos] := by decide

/-- Art. 2:326 onder e en f en 2:330a lid 2: voor elke soort die schadeloosstelling kan vragen, is het bedrag voor een aandeel goed vastgesteld en het aantal aandelen bekend. Het voorstel moet beide noemen. -/
@[artikel "2:326", artikel "2:330a" 2]
def Fusie.schadeloosstellingBepaald (f : Fusie) (t : Fusietoekenning) (c : Concern) (a : Titel7Aandelenfeiten) : Bool :=
  !f.afdeling3 t c .voorstel326 || (f.uittreedgroepen t c a.groepen).all fun g => g.perAandeel.isSome && g.aantal.isSome

/-- Art. 2:326 onder a, c, e en f: een bedrag of aantal dat het voorstel noemt, is het goede. Zo kan het niet naast het goede bedrag nog een ander noemen. -/
@[artikel "2:326"]
def Fusie.vermeldingKlopt (f : Fusie) (t : Fusietoekenning) (c : Concern) (a : Titel7Aandelenfeiten) : Titel7Aandelenvermelding → Bool
  | .betalingen n => n == a.betalingen
  | .intrekking n => n == a.ingetrokken
  | .schadeloosstelling v s d b => (f.uittreedgroepen t c a.groepen).any fun g => g.vennootschap == v && g.soort == s && g.aanduiding == d && g.perAandeel == b
  | .schadeloosstellingHoogstens b => b == titel7SchadeloosstellingHoogstens (f.uittreedgroepen t c a.groepen)
  | _ => true

/-- **Bij twee soorten aandelen heeft elke soort haar eigen bedrag, en kan er niemand uitstappen, dan hoort er geen bedrag in het voorstel.** Het bedrag van de ene soort bij de andere is fout. -/
theorem art2_326_perSoort : let f (v : Rechtsvorm) : Fusie := { partijen := [fusiePartij 1 v [8], fusiePartij 2 .beslotenVennootschap [9, 7]], verkrijger := .partij 1 }; let s := Titel7Aandeelsoort.stemrechtloos; let w := Titel7Aandeelsoort.winstrechtloos
    let klopt (v : Rechtsvorm) (soort : Titel7Aandeelsoort) (bedrag : Nat) := (f v).vermeldingKlopt .verkrijger ⟨[], [fusieAandelen 9 s 10, fusieAandelen 7 w 20]⟩ { fusieAandelenKaal with groepen := [fusieAandelengroep s 50, fusieAandelengroep w 5] } (.schadeloosstelling 2 soort "" (some bedrag))
    klopt .naamlozeVennootschap s 50 = true ∧ klopt .naamlozeVennootschap w 5 = true ∧ klopt .naamlozeVennootschap w 50 = false ∧ klopt .naamlozeVennootschap s 5 = false ∧ klopt .beslotenVennootschap s 50 = false := by decide

/-- Een vermelding van art. 2:312 lid 2 onder b: de statuten of de oprichtingsakte van de verkrijger. -/
@[artikel "2:333a" 3]
def Fusievermelding.onderB : Fusievermelding → Bool
  | .statutenNu | .statutenNaFusie | .ontwerpOprichtingsakte => true
  | _ => false

/-- Art. 2:312, 2:326 en 2:333a lid 3: het voorstel van een fusie met een nv of bv is volledig, door alle besturen opgesteld, en getekend. Een groepsmaatschappij die aandelen toekent, doet mee
als fuserende rechtspersoon; haar statuten staan er dan in, en die van de verkrijger hoeven niet (lid 2 onder b). Elk bedrag dat erin staat, klopt. `os`: per partij de ondertekening, die van de groepsmaatschappij als laatste. -/
@[artikel "2:312" 1, artikel "2:312" 2, artikel "2:326", artikel "2:333a" 3]
def Fusie.voorstelMetAandelen (f : Fusie) (t : Fusietoekenning) (c : Concern) (v : Fusievoorstelfeiten) (a : Titel7Aandelenfeiten) (opgesteldDoor : List Nat)
    (inVoorstel : List Fusievermelding) (overAandelen : List Titel7Aandelenvermelding) (os : List Titel7Ondertekening) : Bool :=
  (f.aandelenvermeldingen t c a).all overAandelen.contains && overAandelen.all (f.vermeldingKlopt t c a) && f.schadeloosstellingBepaald t c a && match f.groep t with
    | some g => (f.fuserend t).all (fun p => opgesteldDoor.contains p.nummer) &&
        (.rechtsvormNaamEnZetel g.nummer :: (f.vermeldingen { v with toekenning := t, concern := c }).filter (!·.onderB)).all inVoorstel.contains && os.length == (f.fuserend t).length && titel7VoorstelGetekend ((f.fuserend t).map (·.vorm)) os
    | none => f.voorstelInOrde { v with toekenning := t, concern := c } opgesteldDoor inVoorstel os

/-- **Vergeet het voorstel de ruilverhouding, dan is het niet volledig, ook al staat alles van art. 2:312 erin.** Neemt een bv haar eigen dochter over, dan hoeft het niet. Geeft de moeder de
aandelen, dan tekent haar bestuur mee, en gaat het om haar statuten, haar winst, haar bestuur en haar reserves. -/
theorem art2_326_voorstel : let f := fusieGroepsvoorbeeld; let g := fusieMoeder .beslotenVennootschap; let k := fusieVoorstelKaal; let a := fusieAandelenKaal; let alle := f.vermeldingen k; let t : Titel7Ondertekening := ⟨[4], [(4, .gezet)], none⟩; let c : Concern := ⟨[], []⟩
    let w (n : Nat) : List Titel7Aandelenvermelding := [.ruilverhouding, .winstVanaf n, .winstMate n]; let s : List Titel7Aandelenvermelding := [.statutenNu 5, .statutenNaFusie 5, .bestuurNaFusie 5, .goodwill 5, .uitkeerbareReserves 5]
    let dochter : Fusie := { f with partijen := [fusiePartij 1 .beslotenVennootschap [8], fusiePartij 2 .beslotenVennootschap [1]] }
    let b := Fusievermelding.rechtsvormNaamEnZetel 5 :: alle.filter (!·.onderB); let eigen (wie : List Nat) (o : List Fusievermelding) (os : List Titel7Ondertekening) (w : List Titel7Aandelenvermelding) := f.voorstelMetAandelen g c k a wie o w os
    f.voorstelMetAandelen .verkrijger c k a [1, 2] alle (w 1) [t, t] = true ∧ f.voorstelMetAandelen .verkrijger c k a [1, 2] alle [] [t, t] = false ∧
    (w 1).all (fun m => !f.voorstelMetAandelen .verkrijger c k a [1, 2] alle ((w 1).filter (· != m)) [t, t]) = true ∧
    f.voorstelMetAandelen .verkrijger c k a [1, 2] (alle.filter (!·.onderB)) (w 1) [t, t] = false ∧ dochter.voorstelMetAandelen .verkrijger c k a [1, 2] alle [] [t, t] = true ∧
    eigen [1, 2, 5] b [t, t, t] (w 5 ++ s) = true ∧ eigen [1, 2, 5] b [t, t, t] (w 1 ++ s) = false ∧ s.all (fun m => !eigen [1, 2, 5] b [t, t, t] (w 5 ++ s.filter (· != m))) = true ∧
    eigen [1, 2] b [t, t, t] (w 5 ++ s) = false ∧ eigen [1, 5] b [t, t, t] (w 5 ++ s) = false ∧ eigen [1, 2, 5] b [t, t] (w 5 ++ s) = false ∧
    eigen [1, 2, 5] (b.drop 1) [t, t, t] (w 5 ++ s) = false ∧ eigen [1, 2, 5] b [t, t, ⟨[4], [(4, .ontbreekt false)], none⟩] (w 5 ++ s) = false ∧
    f.voorstelMetAandelen g c k { a with raadGroepNaFusie := true } [1, 2, 5] b (w 5 ++ s) [t, t, t] = false ∧ f.voorstelMetAandelen g c k { a with raadGroepNaFusie := true } [1, 2, 5] b (.raadNaFusie 5 :: w 5 ++ s) [t, t, t] = true ∧
    Fusievermelding.ontwerpOprichtingsakte.onderB = true := by decide

/-- **Kunnen stemloze aandeelhouders uitstappen, dan moet vaststaan wat zij per aandeel krijgen.** Zonder waardebepaling, of met deskundigen die niet onafhankelijk zijn, is het voorstel niet in orde, ook niet als er een
bedrag in staat. Is de uitkomst van de waardebepaling 50, dan helpt een voorstel dat 0 noemt niet. Bij een verkrijgende bv speelt het niet. -/
theorem art2_326_schadeloosstellingBepaald : let t : Titel7Ondertekening := ⟨[4], [(4, .gezet)], none⟩; let w := fusieDeskundigen 50; let s := Titel7Aandeelsoort.stemrechtloos
    let a (w : Option Titel7Waardebepaling) : Titel7Aandelenfeiten := { fusieAandelenKaal with groepen := [{ vennootschap := 2, soort := s, waarde := w }] }
    let ok (v : Rechtsvorm) (b : Belang) (w : Option Titel7Waardebepaling) (over : List Titel7Aandelenvermelding) := ({ partijen := [fusiePartij 1 v [8], fusiePartij 2 .beslotenVennootschap [9]], verkrijger := .partij 1 } : Fusie).voorstelMetAandelen .verkrijger ⟨[], [b]⟩ fusieVoorstelKaal (a w) [1, 2]
      (fusieVoorbeeld.vermeldingen fusieVoorstelKaal) (.ruilverhouding :: .winstVanaf 1 :: .winstMate 1 :: .gevolgenStemOfWinstrechtloos :: over) [t, t]
    let nv := Rechtsvorm.naamlozeVennootschap; let tien := fusieAandelen 9 s 10; let zegt (bedrag totaal : Option Nat) : List Titel7Aandelenvermelding := [.schadeloosstelling 2 s "" bedrag, .schadeloosstellingHoogstens totaal]
    ok nv tien (some w) (zegt (some 50) (some 500)) = true ∧ ok nv tien (some w) (zegt (some 0) (some 0)) = false ∧ ok nv tien none (zegt none none) = false ∧ ok nv tien (some { w with onafhankelijk := [false] }) (zegt none none) = false ∧
    ok nv { tien with aantal := none } (some w) (zegt (some 50) none) = false ∧ ok nv tien (some { eigenBepalingenGevolgd := none }) (zegt none none) = false ∧ ok .beslotenVennootschap tien none [] = true := by decide

/-- **Een voorstel dat naast het goede bedrag ook een ander noemt, is niet in orde.** De aandeelhouder weet dan niet wat hij krijgt. Dat geldt voor de bijbetaling, de intrekking en de schadeloosstelling, per aandeel en in totaal. -/
theorem art2_326_eenOpgave : let t : Titel7Ondertekening := ⟨[4], [(4, .gezet)], none⟩; let s := Titel7Aandeelsoort.stemrechtloos
    let a : Titel7Aandelenfeiten := { fusieAandelenKaal with geld := 40, intrekking := some { bijAkte := true, inKapitaalVan := 1, ingetrokken := [(1, 7, 70)] }, groepen := [{ vennootschap := 2, soort := s, waarde := some (fusieDeskundigen 50) }] }
    let goed : List Titel7Aandelenvermelding := [.ruilverhouding, .betalingen 40, .winstVanaf 1, .winstMate 1, .intrekking 7, .gevolgenStemOfWinstrechtloos, .schadeloosstelling 2 s "" (some 50), .schadeloosstellingHoogstens (some 500)]
    let ok (extra : List Titel7Aandelenvermelding) := ({ partijen := [fusiePartij 1 .naamlozeVennootschap [8], fusiePartij 2 .beslotenVennootschap [9]], verkrijger := .partij 1 } : Fusie).voorstelMetAandelen .verkrijger ⟨[], [fusieAandelen 9 s 10]⟩ fusieVoorstelKaal a [1, 2]
      (fusieVoorbeeld.vermeldingen fusieVoorstelKaal) (goed ++ extra) [t, t]
    ok [] = true ∧ ok goed = true ∧ [Titel7Aandelenvermelding.betalingen 41, .intrekking 8, .schadeloosstelling 2 s "" (some 60), .schadeloosstelling 2 s "B" (some 50), .schadeloosstelling 3 s "" (some 50), .schadeloosstelling 2 .winstrechtloos "" (some 50),
      .schadeloosstellingHoogstens (some 600), .schadeloosstellingHoogstens none].all (fun m => !ok [m]) = true := by decide

/-! ## De toelichting op de ruilverhouding (art. 2:327) -/

/-- Art. 2:327 onder a–e: de nodige mededelingen; het gewicht alleen "indien meer dan een methode is gebruikt". -/
@[artikel "2:327"]
def titel7Ruilmededelingen (methoden : List String) (bijzondereMoeilijkheden : Bool) : List Titel7Ruilmededeling :=
  methoden.map .methode ++ methoden.map .past ++ methoden.map .waardering ++ (if 1 < methoden.length then [.gewicht] else []) ++ if bijzondereMoeilijkheden then [.moeilijkheden] else []

/-- Art. 2:327: de mededelingen zijn volledig. Zonder methode is er geen ruilverhouding vastgesteld, en of er bijzondere moeilijkheden waren, moet bekend zijn. -/
@[artikel "2:327"]
def titel7RuilmededelingenVolledig (methoden : List String) (bijzondereMoeilijkheden : Option Bool) (gedaan : List Titel7Ruilmededeling) : Bool :=
  !methoden.isEmpty && bijzondereMoeilijkheden.any fun b => (titel7Ruilmededelingen methoden b).all gedaan.contains

/-- Art. 2:313 lid 1, 3 en 4 en 2:333a lid 3: het bestuur van deze partij moet een toelichting geven. Voor lid 4 stemmen ook de aandeelhouders van de groepsmaatschappij in (`instemmers`), en zij geeft zelf ook een
toelichting. -/
@[artikel "2:313" 1, artikel "2:313" 3, artikel "2:313" 4, artikel "2:333a" 3]
def Fusie.toelichtingNodig (f : Fusie) (t : Fusietoekenning) (c : Concern) (p : Fusiepartij) (instemmers : List Nat) : Bool :=
  !fusieAllenStemmenIn (f.fuserend t) instemmers && art2_313_toelichtingNodig f p t c []

/-- Art. 2:313 lid 1, 3 en 4 en 2:327: de toelichting van het bestuur van partij `p` is in orde: zij is niet nodig, of bevat alles van art. 2:313 lid 1 en, als art. 2:327 geldt, ook de
mededelingen over de ruilverhouding. -/
@[artikel "2:327", artikel "2:313" 1, artikel "2:313" 3]
def Fusie.toelichtingMetRuil (f : Fusie) (t : Fusietoekenning) (c : Concern) (p : Fusiepartij) (x : Fusietoelichting) (instemmers : List Nat) : Bool :=
  !f.toelichtingNodig t c p instemmers ||
    (titel7ToelichtingVolledig x.schriftelijk x.onderdelen && (!f.afdeling3 t c .toelichting327 || titel7RuilmededelingenVolledig x.methoden x.bijzondereMoeilijkheden x.overRuil))

/-- **Wie twee methoden gebruikt, legt van allebei de uitkomst uit en ook hoe zwaar zij wegen.** Bij één methode hoeft dat laatste niet. Waren er bijzondere moeilijkheden, dan staan die erbij. -/
theorem art2_327_tweeMethoden : titel7Ruilmededelingen ["beurswaarde"] false = [.methode "beurswaarde", .past "beurswaarde", .waardering "beurswaarde"] ∧
    titel7Ruilmededelingen ["beurswaarde", "kasstroom"] true = [.methode "beurswaarde", .methode "kasstroom", .past "beurswaarde", .past "kasstroom", .waardering "beurswaarde", .waardering "kasstroom", .gewicht, .moeilijkheden] ∧
    titel7RuilmededelingenVolledig [] (some false) [] = false ∧ titel7RuilmededelingenVolledig ["beurswaarde"] (some false) [.methode "beurswaarde", .past "beurswaarde"] = false ∧
    titel7RuilmededelingenVolledig ["beurswaarde"] (some false) [.methode "beurswaarde", .past "beurswaarde", .waardering "beurswaarde"] = true ∧
    titel7RuilmededelingenVolledig ["beurswaarde"] (some true) [.methode "beurswaarde", .past "beurswaarde", .waardering "beurswaarde"] = false ∧ titel7RuilmededelingenVolledig ["beurswaarde"] none [.methode "beurswaarde", .past "beurswaarde", .waardering "beurswaarde"] = false := by decide

/-- **Neemt een bv haar eigen dochter over, dan legt de dochter niets uit en de moeder alles behalve de ruilverhouding.** Bij twee vreemde bv's hoort die erbij, tenzij alle aandeelhouders
van een toelichting afzien. Geeft een moeder de aandelen, dan legt ook zij het uit, en moeten ook haar aandeelhouders ermee instemmen dat het niet hoeft. -/
theorem art2_327_naast313 : let p (n : Nat) (h : List Nat) : Fusiepartij := fusiePartij n .beslotenVennootschap h; let alle : List Titel7Toelichtingsonderdeel := [.redenen, .gevolgenWerkzaamheden, .juridisch, .economisch, .sociaal]
    let f (h : List Nat) : Fusie := { partijen := [p 1 [8], p 2 h], verkrijger := .partij 1 }
    let met (t : Fusietoekenning) (g : Fusie) (q : Fusiepartij) (i : List Nat) (o : List Titel7Toelichtingsonderdeel) (m : List Titel7Ruilmededeling) := g.toelichtingMetRuil t ⟨[], []⟩ q { schriftelijk := true, onderdelen := o, methoden := ["beurswaarde"], bijzondereMoeilijkheden := some false, overRuil := m } i
    let goed := met .verkrijger; let m := titel7Ruilmededelingen ["beurswaarde"] false; let g := met (fusieMoeder .beslotenVennootschap) fusieGroepsvoorbeeld; let vijf := p 5 [4]
    goed (f [1]) (p 2 [1]) [] [] [] = true ∧ goed (f [1]) (p 1 [8]) [] [] [] = false ∧ goed (f [1]) (p 1 [8]) [] alle [] = true ∧
    goed (f [9]) (p 2 [9]) [] alle [] = false ∧ goed (f [9]) (p 2 [9]) [] alle m = true ∧ goed (f [9]) (p 2 [9]) [] [] m = false ∧ goed (f [9]) (p 2 [9]) [8, 9] [] [] = true ∧ goed (f [9]) (p 2 [9]) [8] [] [] = false ∧
    g vijf [] [] [] = false ∧ g vijf [] alle m = true ∧ g vijf [5, 9] [] [] = false ∧ g vijf [5, 9, 4] [] [] = true ∧ g (p 2 [9]) [5, 9] [] [] = false := by decide

/-! ## De accountant (art. 2:328) -/

/-- Wat een accountant voor één partij deed. Personen en partijen zijn nummers. -/
@[artikel "2:328" 1, artikel "2:328" 2]
structure Titel7Accountant where
  partij : Nat
  persoon : Nat
  beroep : Controleur
  doorBestuurAangewezen : Bool
  voorstelOnderzocht : Bool
  /-- "mede gelet op de bijgevoegde stukken". -/
  stukkenBekeken : Bool
  /-- Zijn oordeel of de ruilverhouding redelijk is; `none`: dat ontbreekt. -/
  ruilverhoudingRedelijk : Option Bool
  /-- Hij verklaart dat de waarde genoeg is (art. 2:328 lid 1, tweede volzin). -/
  verklaartDekking : Bool
  /-- Zijn verslag met een oordeel over de mededelingen van art. 2:327; `none`: geen verslag. -/
  oordeelMededelingen : Option Bool
  deriving DecidableEq, Repr

/-- Voor voorbeelden: een registeraccountant die alles deed wat lid 1, eerste volzin, en lid 2 vragen, en over de dekking niets zei. -/
def fusieAccountant (partij persoon : Nat) : Titel7Accountant :=
  { partij, persoon, beroep := .registeraccountant, doorBestuurAangewezen := true, voorstelOnderzocht := true, stukkenBekeken := true, ruilverhoudingRedelijk := some true, verklaartDekking := false, oordeelMededelingen := some true }

/-- Art. 2:328 lid 1: "Een door het bestuur aangewezen accountant als bedoeld in artikel 393". -/
@[artikel "2:328" 1]
def Titel7Accountant.aangewezen (a : Titel7Accountant) : Bool := a.beroep.bevoegd && a.doorBestuurAangewezen

/-- Art. 2:328 lid 1, eerste volzin: hij onderzocht het voorstel en verklaarde of de ruilverhouding naar zijn oordeel redelijk is. -/
@[artikel "2:328" 1]
def Titel7Accountant.ruilverklaring (a : Titel7Accountant) : Bool := a.aangewezen && a.voorstelOnderzocht && a.stukkenBekeken && a.ruilverhoudingRedelijk.isSome

/-- Art. 2:328 lid 2: hij maakte een verslag met zijn oordeel over de mededelingen. -/
@[artikel "2:328" 2]
def Titel7Accountant.verslag (a : Titel7Accountant) : Bool := a.aangewezen && a.oordeelMededelingen.isSome

/-- Art. 2:328 lid 1, tweede volzin: de waarde is ten minste het nominaal gestorte bedrag op de toegekende aandelen, "vermeerderd met betalingen" en "vermeerderd met het totaal bedrag van de
schadeloosstelling". -/
@[artikel "2:328" 1]
def titel7Gedekt (waarde : Int) (nominaalGestort betalingen schadeloosstelling : Nat) : Bool := decide (((nominaalGestort + betalingen + schadeloosstelling : Nat) : Int) ≤ waarde)

/-- Het eigen vermogen van één verdwijnende vennootschap. -/
@[artikel "2:328" 1]
structure Titel7EigenVermogen where
  partij : Nat
  bedrag : Int
  /-- De dag waarnaar het is bepaald. De dag van haar cijfers staat hier niet: die volgt uit de cijfers zelf (`Titel7Cijfers.peildagen`). -/
  naarDag : Dag
  /-- "bij toepassing van in het maatschappelijke verkeer als aanvaardbaar beschouwde waarderingsmethoden". -/
  aanvaardbareMethode : Bool
  deriving DecidableEq, Repr

/-- Art. 2:328 lid 1, tweede volzin: "de dag waarop haar jaarrekening of tussentijdse vermogensopstelling betrekking heeft": het einde van het laatste vastgestelde boekjaar, zolang die cijfers vers genoeg zijn (art. 2:313 lid 2), of de
stand van de goede opstelling die het bestuur maakte. -/
@[artikel "2:328" 1, artikel "2:313" 2]
def Titel7Cijfers.peildagen (c : Titel7Cijfers) : List Dag :=
  (if c.stand.tussentijdsNodig then [] else c.stand.eindeLaatsteVastgesteld.toList) ++ ((c.tussenstand.filter (·.inOrde)).map (·.standPer)).toList

/-- Art. 2:328 lid 1, tweede volzin: "de som van de eigen vermogens van de verdwijnende vennootschappen" is genoeg, elk naar de dag van haar eigen cijfers. `verdwijnend`: hun nummers, in de volgorde van de vermogens. -/
@[artikel "2:328" 1]
def titel7VermogensGenoeg (vermogens : List Titel7EigenVermogen) (verdwijnend : List Nat) (cijfers : List Titel7Cijfers) (nominaalGestort betalingen schadeloosstelling : Nat) : Bool :=
  vermogens.map (·.partij) == verdwijnend && vermogens.all (fun v => cijfers.any (fun c => c.partij == v.partij && c.peildagen.contains v.naarDag) && v.aanvaardbareMethode) &&
    titel7Gedekt (vermogens.map (·.bedrag)).sum nominaalGestort betalingen schadeloosstelling

/-- Art. 2:328 lid 1, tweede volzin: die verklaring is nodig: "indien de verkrijgende vennootschap een naamloze vennootschap is", of de groepsmaatschappij op wie haar plichten rusten. -/
@[artikel "2:328" 1, artikel "2:333a" 3]
def Fusie.dekkingsverklaringNodig (f : Fusie) (t : Fusietoekenning) : Bool := f.verkrijgersvorm == some .naamlozeVennootschap || f.toekennersvorm t == some .naamlozeVennootschap

/-- Art. 2:328 lid 6: "de aandeelhouders van de fuserende vennootschappen" stemmen er allemaal mee in, ook die van een groepsmaatschappij die de aandelen toekent (art. 2:333a lid 3). -/
@[artikel "2:328" 6, artikel "2:333a" 3]
def Fusie.zonderRuilonderzoek (f : Fusie) (t : Fusietoekenning) (instemmers : List Nat) : Bool := fusieAllenStemmenIn ((f.fuserend t).filter (·.vennootschap)) instemmers

/-- Art. 2:328 lid 1, 2 en 6: voor elke fuserende vennootschap ligt er wat nodig is. Stemmen alle aandeelhouders in, dan "blijven buiten toepassing" de eerste volzin van lid 1 en lid 2; de tweede
volzin van lid 1 niet. Wat op de aandelen is gestort, volgt uit wat er wordt toegekend (`Fusie.toegekend`). `cijfers`: die van de laatste ronde. `toelichtingNodig`: het bestuur van deze vennootschap moet een toelichting geven (`Fusie.toelichtingNodig`); anders valt er over de mededelingen van art. 2:327 niets te oordelen. -/
@[artikel "2:328" 1, artikel "2:328" 2, artikel "2:328" 6]
def Fusie.accountantInOrde (f : Fusie) (t : Fusietoekenning) (c : Concern) (a : Titel7Aandelenfeiten) (accountants : List Titel7Accountant) (vermogens : List Titel7EigenVermogen)
    (cijfers : List Titel7Cijfers) (instemmers : List Nat) (toelichtingNodig : Nat → Bool := fun _ => true) : Bool :=
  let ingestemd := f.zonderRuilonderzoek t instemmers
  let dekking := f.dekkingsverklaringNodig t
  let genoeg := (f.toegekend t c a fun _ => 0).any fun nominaal => (titel7SchadeloosstellingHoogstens (f.uittreedgroepen t c a.groepen)).any fun hoogstens =>
    titel7VermogensGenoeg vermogens ((f.verdwijnend.filter (·.vennootschap)).map (·.nummer)) cijfers (nominaal - a.nogTeStorten) a.betalingen hoogstens
  !f.afdeling3 t c .accountant328 || (f.vennootschappen t).all fun n =>
    (ingestemd && !dekking) || accountants.any fun c => c.partij == n && (ingestemd || (c.ruilverklaring && (c.verslag || !toelichtingNodig n))) && (!dekking || (c.aangewezen && c.verklaartDekking && genoeg))

/-- **De accountant moet het zeggen, niet goedvinden.** Een oordeel dat de ruilverhouding onredelijk is, is ook een verklaring. Een boekhouder, een accountant die een ander dan het bestuur koos,
en een accountant zonder oordeel tellen niet. Elke bv heeft er een nodig. -/
theorem art2_328_lid1_2_verklaring : let f := fusieVoorbeeld; let c : Titel7Accountant := fusieAccountant 1 70
    let ok (c : Titel7Accountant) := f.accountantInOrde .verkrijger ⟨[], []⟩ fusieAandelenKaal [c, { c with partij := 2, persoon := 71 }] [] [] []
    ok c = true ∧ ok { c with ruilverhoudingRedelijk := some false, oordeelMededelingen := some false } = true ∧ ok { c with ruilverhoudingRedelijk := none } = false ∧ ok { c with oordeelMededelingen := none } = false ∧
    ok { c with beroep := .ander } = false ∧ ok { c with doorBestuurAangewezen := false } = false ∧ ok { c with voorstelOnderzocht := false } = false ∧ ok { c with stukkenBekeken := false } = false ∧
    f.accountantInOrde .verkrijger ⟨[], []⟩ fusieAandelenKaal [c] [] [] [] = false ∧ { c with beroep := .ander }.verslag = false ∧
    { f with partijen := [fusiePartij 1 .beslotenVennootschap [], fusiePartij 2 .beslotenVennootschap [1]] }.accountantInOrde .verkrijger ⟨[], []⟩ fusieAandelenKaal [] [] [] [] = true := by decide

/-- **Is er geen toelichting, dan valt er ook niets over te oordelen.** Zien alle aandeelhouders van de toelichting af maar niet van de accountant, dan moet die nog wel zeggen of de ruilverhouding redelijk is, maar een verslag
over de mededelingen van het bestuur hoeft hij niet te maken. -/
theorem art2_328_lid2_zonderToelichting : let f := fusieVoorbeeld; let c (n : Nat) : Titel7Accountant := { fusieAccountant n (70 + n) with oordeelMededelingen := none }; let t := Fusietoekenning.verkrijger
    let ok (cs : List Titel7Accountant) (i : List Nat) := f.accountantInOrde t ⟨[], []⟩ fusieAandelenKaal cs [] [] [] fun n => f.partijen.any fun p => p.nummer == n && f.toelichtingNodig t ⟨[], []⟩ p i
    ok [c 1, c 2] [] = false ∧ ok [c 1, c 2] [8, 9] = true ∧ ok [c 1, c 2] [8] = false ∧ ok [c 1, { c 2 with ruilverhoudingRedelijk := none }] [8, 9] = false := by decide

/-- **Is de verkrijger een nv, dan moet wat er binnenkomt de nieuwe aandelen dekken.** Bij 1.000 aan aandelen, 40 bijbetaling en hoogstens 500 schadeloosstelling is 1.540 genoeg en 1.539 niet.
Dat blijft nodig als alle aandeelhouders van het andere onderzoek afzien. Bij een bv is er dan helemaal geen accountant nodig. Zegt de accountant
alles over de ruilverhouding maar niets over de dekking, dan is dat bij een nv niet genoeg en bij een bv wel. -/
theorem art2_328_lid1_6_nv : let d := Datum.nr ⟨2025, 12, 31⟩; let l : Concern := ⟨[], [fusieAandelen 9 .stemrechtloos 10]⟩; let p := fusiePartij; let bv := Rechtsvorm.beslotenVennootschap; let nv := Rechtsvorm.naamlozeVennootschap
    let f (v : Rechtsvorm) : Fusie := { partijen := [p 1 v [8], p 2 bv [9], p 3 bv [7]], verkrijger := .partij 1 }; let a : Titel7Aandelenfeiten := { fusieAandelenKaal with geld := 40, nominaalToegekend := some 1000, groepen := [fusieAandelengroep .stemrechtloos 50] }
    let c (n : Nat) : Titel7Accountant := { fusieAccountant n (70 + n) with verklaartDekking := true, ruilverhoudingRedelijk := none, oordeelMededelingen := none }; let cs := [c 1, c 2, c 3]
    let j (n : Nat) : Titel7Cijfers := { partij := n, boekjaren := [], stand := ⟨some d, Datum.nr ⟨2026, 5, 1⟩, false⟩, jaarrekeningMoetTerInzage := true }
    let e (n : Nat) (b : Int) : Titel7EigenVermogen := { partij := n, bedrag := b, naarDag := d, aanvaardbareMethode := true }; let met (a : Titel7Aandelenfeiten) (es : List Titel7EigenVermogen) := (f nv).accountantInOrde .verkrijger l a cs es [j 2, j 3] [8, 9, 7]
    let ok (v : Rechtsvorm) (cs : List Titel7Accountant) (es : List Titel7EigenVermogen) (i : List Nat) := (f v).accountantInOrde .verkrijger l a cs es [j 2, j 3] i
    ok nv cs [e 2 1600, e 3 (-60)] [8, 9, 7] = true ∧ ok nv cs [e 2 1600, e 3 (-61)] [8, 9, 7] = false ∧ ok nv cs [e 2 1600] [8, 9, 7] = false ∧
    met { a with nogTeStorten := 1 } [e 2 1600, e 3 (-61)] = true ∧ met { a with nominaalToegekend := none } [e 2 9000, e 3 0] = false ∧ met { a with groepen := [] } [e 2 9000, e 3 0] = false ∧
    ok nv cs [e 2 1600, { e 3 (-60) with naarDag := d + 1 }] [8, 9, 7] = false ∧ ok nv cs [e 2 1600, { e 3 (-60) with aanvaardbareMethode := false }] [8, 9, 7] = false ∧
    ok nv [c 1, c 2, { c 3 with verklaartDekking := false }] [e 2 1600, e 3 (-60)] [8, 9, 7] = false ∧ ok nv [c 1, c 2, { c 3 with beroep := .ander }] [e 2 1600, e 3 (-60)] [8, 9, 7] = false ∧
    ok nv cs [e 2 1600, e 3 (-60)] [8, 9] = false ∧ ok nv (cs.map fun c => { c with ruilverhoudingRedelijk := some true, oordeelMededelingen := some true }) [e 2 1600, e 3 (-60)] [] = true ∧
    (let gewoon := [1, 2, 3].map fun n => fusieAccountant n (70 + n); ok nv gewoon [e 2 1600, e 3 (-60)] [] = false ∧ ok bv gewoon [] [] = true) ∧
    ok bv [] [] [8, 9, 7] = true ∧ ok bv [] [] [8, 7] = false := by decide +kernel

/-- **Het eigen vermogen wordt bepaald naar de dag van de cijfers die echt bij de stukken liggen.** Zijn de jaarcijfers over 2025 nog vers genoeg, dan is dat 31 december 2025. Wordt het voorstel in september neergelegd, dan zijn zij te oud en
telt alleen de dag van de tussentijdse opstelling. Zonder goede cijfers, of met alleen die van een ander, is er geen dag. -/
theorem art2_328_lid1_dagVanDeCijfers : let dec := Datum.nr ⟨2025, 12, 31⟩; let mei := Datum.nr ⟨2026, 5, 1⟩; let sep := Datum.nr ⟨2026, 9, 1⟩; let juli := Datum.nr ⟨2026, 7, 1⟩
    let c (op : Dag) (t : Option Titel7Tussenstand) : Titel7Cijfers := { partij := 2, boekjaren := [], stand := ⟨some dec, op, false⟩, jaarrekeningMoetTerInzage := true, tussenstand := t }
    let genoeg (c : Titel7Cijfers) (dag : Dag) := titel7VermogensGenoeg [{ partij := 2, bedrag := 100, naarDag := dag, aanvaardbareMethode := true }] [2] [c] 100 0 0
    genoeg (c mei none) dec = true ∧ genoeg (c mei none) mei = false ∧ genoeg (c sep none) dec = false ∧ genoeg (c sep (some (titel7Voorbeeldstand juli sep))) juli = true ∧ genoeg (c sep (some (titel7Voorbeeldstand juli sep))) dec = false ∧
    genoeg (c sep (some (titel7Voorbeeldstand mei sep))) mei = false ∧ genoeg { c mei none with partij := 3 } dec = false := by decide +kernel

/-- **Geeft een moeder-nv de aandelen in plaats van de verkrijgende bv, dan is de dekkingsverklaring ook nodig.** Daarvoor telt ook de nieuwe nv die de partijen samen oprichten. Ook de
moeder zelf heeft een accountant nodig, en haar aandeelhouders moeten meedoen als iedereen van het onderzoek afziet. -/
theorem art2_328_lid1_moeder : let f := fusieGroepsvoorbeeld; let g := fusieMoeder; let c (n : Nat) : Titel7Accountant := fusieAccountant n (70 + n); let bv := Rechtsvorm.beslotenVennootschap; let l : Concern := ⟨[], []⟩
    f.dekkingsverklaringNodig .verkrijger = false ∧ f.dekkingsverklaringNodig (g .naamlozeVennootschap) = true ∧ f.dekkingsverklaringNodig (g bv) = false ∧
    { f with verkrijger := .nieuw 3 .naamlozeVennootschap }.dekkingsverklaringNodig .verkrijger = true ∧ { f with verkrijger := .nieuw 3 .naamlozeVennootschap }.dekkingsverklaringNodig (g bv) = true ∧
    f.accountantInOrde (g bv) l fusieAandelenKaal [c 1, c 2] [] [] [] = false ∧ f.accountantInOrde (g bv) l fusieAandelenKaal [c 1, c 2, c 5] [] [] [] = true ∧
    f.accountantInOrde (g bv) l fusieAandelenKaal [] [] [] [5, 9] = false ∧ f.accountantInOrde (g bv) l fusieAandelenKaal [] [] [] [5, 9, 4] = true ∧ f.accountantInOrde .verkrijger l fusieAandelenKaal [] [] [] [5, 9] = true := by decide

/-- **Houdt de verkrijger zelf stemloze aandelen in de bv die verdwijnt, dan tellen die niet mee voor de schadeloosstelling in het voorstel** (art. 2:326 onder e en f): zij vervallen zonder vergoeding (art. 2:325 lid 4). Ook niet als een stroman ze voor haar houdt, of als zij van de
moeder zijn die de aandelen geeft. Alleen de vier aandelen van 9 tellen: 200 euro. Heeft verder niemand zulke aandelen, dan hoeft er geen schadeloosstelling te zijn vastgesteld, en noemt het voorstel er geen. Over de gevolgen voor
stemloze aandelen (onder d) zegt deze stelling niets. Met 1.000 euro aan nieuwe aandelen verklaart de accountant over 1.200 euro. -/
theorem art2_326_eigenStemloos (b : Bool) : let s := Titel7Aandeelsoort.stemrechtloos; let nv := Rechtsvorm.naamlozeVennootschap; let f : Fusie := { partijen := [fusiePartij 1 nv [8], fusiePartij 2 .beslotenVennootschap [1, 9, 6, 5]], verkrijger := .partij 1 }
    let eigen := fusieAandelen 1 s 10; let stroman := { fusieAandelen 6 s 5 with houding := .voorRekeningVan 1 b }; let negen := fusieAandelen 9 s 4; let vijf := fusieAandelen 5 s 3; let g := [fusieAandelengroep s 50]; let moeder := fusieMoeder nv
    let hoogstens (t : Fusietoekenning) (bs : List Belang) := titel7SchadeloosstellingHoogstens (f.uittreedgroepen t ⟨[], bs⟩ g); let bepaald (bs : List Belang) := f.schadeloosstellingBepaald .verkrijger ⟨[], bs⟩ fusieAandelenKaal
    let zegt (bs : List Belang) := (f.aandelenvermeldingen .verkrijger ⟨[], bs⟩ fusieAandelenKaal).contains (.schadeloosstelling 2 s "" none)
    let j : Titel7Cijfers := { partij := 2, boekjaren := [], stand := ⟨some 100, 150, false⟩, jaarrekeningMoetTerInzage := true }
    let gedekt (bedrag : Int) := f.accountantInOrde .verkrijger ⟨[], [eigen, stroman, negen]⟩ { fusieAandelenKaal with nominaalToegekend := some 1000, groepen := g } ([1, 2].map fun n => { fusieAccountant n 70 with verklaartDekking := true }) [{ partij := 2, bedrag, naarDag := 100, aanvaardbareMethode := true }] [j] []
    hoogstens .verkrijger [eigen, stroman, negen] = some 200 ∧ hoogstens .verkrijger [negen, vijf] = some 350 ∧ hoogstens moeder [negen, vijf] = some 200 ∧
    bepaald [eigen, stroman] = true ∧ bepaald [eigen, stroman, negen] = false ∧ zegt [eigen, stroman] = false ∧ zegt [eigen, stroman, negen] = true ∧ gedekt 1200 = true ∧ gedekt 1199 = false := by cases b <;> decide +kernel

/-- De goedkeuring voor een gedeelde accountant. -/
@[artikel "2:328" 3]
structure Titel7Gedeeldeaccountant where
  /-- Wie erom vroegen. -/
  verzoekers : List Nat
  /-- De voorzitter van deze kamer keurde de aanwijzing goed; `none`: niemand. -/
  doorVoorzitterVan : Option WetOpDeRechterlijkeOrganisatie.Kamer
  deriving DecidableEq, Repr

/-- Art. 2:328 lid 3: deze aanwijzingen mogen. Zijn twee of meer partijen nv's, dan mag een persoon alleen voor meer partijen accountant zijn als "de voorzitter van de ondernemingskamer van het
gerechtshof Amsterdam" (art. 66 Wet op de rechterlijke organisatie) dat "op hun eenparige verzoek heeft goedgekeurd". `partijen`: zonder
een groepsmaatschappij die aandelen toekent, want die "blijft … buiten beschouwing" (art. 2:333a lid 3). -/
@[artikel "2:328" 3, artikel "2:333a" 3]
def titel7ZelfdeAccountantMag (partijen : List (Nat × Rechtsvorm)) (accountants : List Titel7Accountant) (goedkeuring : Option Titel7Gedeeldeaccountant) : Bool :=
  let nvs := (partijen.filter (·.2 == .naamlozeVennootschap)).map (·.1)
  let telt := accountants.filter fun a => partijen.any (·.1 == a.partij)
  decide (nvs.length < 2) || !telt.any (fun a => telt.any fun b => a.partij != b.partij && a.persoon == b.persoon) || goedkeuring.any fun g => g.doorVoorzitterVan == some .ondernemingskamer && nvs.all g.verzoekers.contains

/-- Art. 2:328 lid 4: deze persoon mag bij deze partij onderzoek doen: "bij alle fuserende vennootschappen gelijkelijk". -/
@[artikel "2:328" 4]
def titel7MagOnderzoeken (vennootschappen : List Nat) (accountants : List Titel7Accountant) (persoon bij : Nat) : Bool :=
  vennootschappen.contains bij && accountants.any fun a => a.persoon == persoon && a.aangewezen && vennootschappen.contains a.partij

/-- **Twee nv's kunnen alleen samen één accountant nemen als zij dat allebei aan de voorzitter van de ondernemingskamer vragen en hij ja zegt.** Twee bv's, of een nv en een bv, hebben niemand nodig. Een
moeder-nv die de aandelen geeft, telt hier niet mee. Elke accountant mag bij alle partijen in de boeken, ook als de andere partij een eigen accountant heeft. -/
theorem art2_328_lid3_4_eenAccountant : let nv := Rechtsvorm.naamlozeVennootschap; let bv := Rechtsvorm.beslotenVennootschap; let c (n p : Nat) : Titel7Accountant := fusieAccountant n p; let samen := [c 1 70, c 2 70]
    titel7ZelfdeAccountantMag [(1, nv), (2, nv)] samen none = false ∧ titel7ZelfdeAccountantMag [(1, nv), (2, nv)] samen (some ⟨[1, 2], some .ondernemingskamer⟩) = true ∧ titel7ZelfdeAccountantMag [(1, nv), (2, nv)] samen (some ⟨[1], some .ondernemingskamer⟩) = false ∧
    titel7ZelfdeAccountantMag [(1, nv), (2, nv)] samen (some ⟨[1, 2], none⟩) = false ∧ titel7ZelfdeAccountantMag [(1, nv), (2, nv)] samen (some ⟨[1, 2], some .ondernemingszakenDenHaag⟩) = false ∧
    WetOpDeRechterlijkeOrganisatie.Kamer.ondernemingskamer.alleenHof = some .amsterdam ∧ titel7ZelfdeAccountantMag [(1, nv), (2, nv)] [c 1 70, c 2 71] none = true ∧ titel7ZelfdeAccountantMag [(1, nv), (2, bv)] samen none = true ∧
    titel7ZelfdeAccountantMag [(1, bv), (2, bv)] samen none = true ∧ titel7ZelfdeAccountantMag [(1, nv), (2, nv), (3, bv)] [c 1 70, c 2 71, c 3 70] none = false ∧
    titel7ZelfdeAccountantMag [(1, nv), (2, nv)] [c 1 70, c 2 71, c 5 70] none = true ∧
    titel7MagOnderzoeken [1, 2] samen 70 2 = true ∧ titel7MagOnderzoeken [1, 2] [c 1 70] 70 2 = true ∧ titel7MagOnderzoeken [1, 2] [c 1 70, c 2 71] 70 2 = true ∧ titel7MagOnderzoeken [1, 2] [c 1 70, c 2 71] 71 1 = true ∧ titel7MagOnderzoeken [1, 2] [c 1 70] 70 4 = false ∧ titel7MagOnderzoeken [1, 2] [c 1 70] 71 1 = false ∧
    titel7MagOnderzoeken [1, 2] [{ c 1 70 with beroep := .ander }] 70 1 = false ∧ titel7MagOnderzoeken [1, 2] [c 4 70] 70 1 = false := by decide

/-- Art. 2:328 lid 5: dit lid van art. 2:314 geldt voor het stuk: het hele artikel voor de verklaring, "de leden 2 en 3" voor het verslag. -/
@[artikel "2:328" 5]
def Titel7Accountantsstuk.volgt314 : Titel7Accountantsstuk → Nat → Bool
  | .verklaring _, lid => decide (1 ≤ lid) && decide (lid ≤ 6)
  | .verslag _, lid => lid == 2 || lid == 3

/-- De stukken die er van de accountants moeten zijn. `partijen`: per vennootschap of haar bestuur een toelichting moet geven; zonder toelichting is er geen verslag. `zonderRuil`: de aandeelhouders stemden in (lid 6).
Na een wijziging van het voorstel (`gewijzigd`, art. 2:314 lid 5) gaat het om de stukken die opnieuw worden neergelegd. -/
@[artikel "2:328" 2, artikel "2:328" 5, artikel "2:328" 6]
def titel7Accountantsstukken (partijen : List (Nat × Bool)) (zonderRuil dekking gewijzigd : Bool) : List Titel7Accountantsstuk :=
  (partijen.flatMap fun (n, toelichting) => (if zonderRuil && !dekking then [] else [.verklaring n]) ++ if zonderRuil || !toelichting then [] else [.verslag n]).filter fun s => !gewijzigd || s.volgt314 5

/-- Dezelfde ronde, met op dezelfde dag ook deze stukken bij het register en op kantoor. -/
def Titel7Ronde.metStukken (r : Titel7Ronde) (register kantoor : List Titel7Stuk) : Titel7Ronde :=
  { r with neerlegging := { r.neerlegging with bijRegister := r.neerlegging.bijRegister ++ register, opKantoor := r.neerlegging.opKantoor ++ kantoor } }

/-- Art. 2:328 lid 5: dit stuk ligt op dag `op` bij één vennootschap zoals art. 2:314 vraagt: bij het register (lid 1), op kantoor (lid 2), en met een goede aankondiging (lid 3). Een stuk dat eerst ontbrak, mag net als de andere stukken later
worden aangevuld (`Titel7Aanvulling`) en telt vanaf die dag. `blad`: over de grens de Staatscourant (art. 2:333e lid 3). -/
@[artikel "2:328" 5]
def Titel7Accountantsstuk.ligt (s : Titel7Accountantsstuk) (r : Titel7Ronde) (vorm : Rechtsvorm) (op : Dag) (blad : Titel7Blad := .landelijkDagblad) : Bool :=
  (!s.volgt314 1 || (r.neerlegging.registerdag (.accountant s)).any (· ≤ op)) && (!s.volgt314 2 || r.neerlegging.ligtOpKantoor (.accountant s) op) &&
    (!s.volgt314 3 || (r.voorstelAangekondigdOp (titel7AdresNodig [vorm]) blad).isSome)

/-- **De verklaring van de accountant is openbaar, zijn verslag ligt alleen op kantoor.** De aandeelhouders kunnen allebei lezen, een buitenstaander alleen de verklaring. Zien de aandeelhouders
van het onderzoek af, dan blijft bij een nv de verklaring over de dekking over. Geeft een bestuur geen toelichting, dan is er over zijn mededelingen geen verslag.
Komt een stuk te laat, dan is het in orde vanaf de dag dat het er ligt. Ook het verslag vraagt een aankondiging, want art. 2:314 lid 3 geldt ervoor. -/
theorem art2_328_lid5_stukken : let d := Datum.nr ⟨2026, 5, 1⟩; let bv := Rechtsvorm.beslotenVennootschap; let k := titel7Accountantsstukken [(1, true), (2, true)] false false false; let v : List Titel7Accountantsstuk := [.verklaring 1, .verklaring 2]
    let r (register kantoor : List Titel7Accountantsstuk) : Titel7Ronde := (titel7Voorbeeldronde 1 d).metStukken (register.map .accountant) (kantoor.map .accountant); let ok (r : Titel7Ronde) (op : Dag) := k.all (·.ligt r bv op)
    let met (f : Titel7Neerlegging → Titel7Neerlegging) : Titel7Ronde := { r v k with neerlegging := f (r v k).neerlegging }
    k = [.verklaring 1, .verslag 1, .verklaring 2, .verslag 2] ∧ titel7Accountantsstukken [(1, true)] true false false = [] ∧ titel7Accountantsstukken [(1, true)] true true false = [.verklaring 1] ∧
    titel7Accountantsstukken [(1, true), (2, false)] false false false = [.verklaring 1, .verslag 1, .verklaring 2] ∧
    titel7Accountantsstukken [(1, true), (2, true)] false true true = v ∧ ok (r v k) d = true ∧ ok (r [.verklaring 1] k) d = false ∧ ok (r v v) d = false ∧ ok { r v k with aankondiging := none } d = false ∧
    (Titel7Accountantsstuk.verslag 1).ligt (r v k) bv d = true ∧ (Titel7Accountantsstuk.verslag 1).ligt { r v k with aankondiging := none } bv d = false ∧
    ok (met fun n => { n with kantoorOp := some (d + 1) }) d = false ∧ ok (met fun n => { n with kantoorOp := some (d + 1) }) (d + 1) = true ∧ ok (met fun n => { n with plaats := .elders }) d = false ∧
    (let later := met fun n => { n with bijRegister := [.voorstel], opKantoor := [.voorstel], aanvullingen := [⟨d + 9, v.map .accountant, k.map .accountant⟩] }; ok later (d + 8) = false ∧ ok later (d + 9) = true) ∧
    [0, 1, 2, 3, 4, 5, 6, 7].filter (Titel7Accountantsstuk.verslag 1).volgt314 = [2, 3] ∧ [0, 1, 2, 3, 4, 5, 6, 7].filter (Titel7Accountantsstuk.verklaring 1).volgt314 = [1, 2, 3, 4, 5, 6] := by decide +kernel

/-! ## Wie nog meer de stukken mag zien (art. 2:329) -/

/-- Iemand die bij een vennootschap komt kijken zonder dat hij als aandeelhouder of houder van een bijzonder recht komt. -/
@[artikel "2:329"]
inductive Titel7Meekijker where
  /-- Houder van een certificaat van aandelen in een nv; `metMedewerking`: "met medewerking van een naamloze vennootschap uitgegeven". -/
  | certificaathouderNv (metMedewerking : Bool)
  /-- Iemand in een bv; of hij vergaderrecht heeft, zegt art. 2:227 lid 2. -/
  | inBv (persoon : Vergaderpersoon)
  deriving DecidableEq, Repr

/-- Art. 2:329: als wie hij bij een vennootschap met deze rechtsvorm de stukken wil zien. -/
@[artikel "2:329", artikel "2:227" 2]
def Titel7Meekijker.alsInzager (m : Titel7Meekijker) (vorm : Rechtsvorm) : Titel7Inzager := match m with
  | .certificaathouderNv medewerking => if vorm == .naamlozeVennootschap && medewerking then .certificaathouderOfVergadergerechtigde else .ander
  | .inBv p => if vorm == .beslotenVennootschap && p.vergaderrecht then .certificaathouderOfVergadergerechtigde else .ander

/-- Art. 2:329: wie naast leden, aandeelhouders en houders van een bijzonder recht onder art. 2:314 lid 2 vallen (`geldt`: afdeling 3 of 5 is van toepassing). Het argument `kring` van
`Titel7Inzager.mag` en `Fusie.inzage`. -/
@[artikel "2:329"]
def titel7Inzagekring (geldt : Bool) : List Titel7Inzager := if geldt then [.certificaathouderOfVergadergerechtigde] else []

/-- Art. 2:314 lid 2, 2:329 en 2:333a lid 3: deze persoon, die bij partij `eigen` hoort, kan de stukken op dag `op` inzien op het adres van partij `bij`. Geeft een groepsmaatschappij de aandelen, dan liggen de
stukken ook bij haar, voor haar eigen mensen en na de fusie zes maanden voor iedereen die bij een fuserende rechtspersoon hoorde. -/
@[artikel "2:329", artikel "2:314" 2, artikel "2:333a" 3]
def Fusie.inzageMeekijker (f : Fusie) (t : Fusietoekenning) (c : Concern) (eigen : Fusiepartij) (bij : Nat) (m : Titel7Meekijker) (neergelegd : Dag) (akteOp : Option Dag) (op : Dag) : Bool :=
  (f.fuserend t).contains eigen && f.inzage bij eigen.nummer (m.alsInzager eigen.vorm) (titel7Inzagekring (f.afdeling3 t c .inzage329)) neergelegd akteOp op ((f.groep t).map (·.nummer))

/-- **Ook een certificaathouder met vergaderrecht in een bv mag de fusiestukken lezen**, tot de fusie en bij de verkrijger nog zes maanden. Zonder vergaderrecht niet. Bij een nv telt of zij
aan de certificaten meewerkte. Dit blijft gelden als een stichting haar eigen bv of nv overneemt. -/
theorem art2_329_meekijkers : let n := Datum.nr ⟨2026, 4, 1⟩; let akte := some (Datum.nr ⟨2026, 6, 30⟩); let p (i : Nat) (v : Rechtsvorm) (h : List Nat) : Fusiepartij := fusiePartij i v h
    let f (a b : Fusiepartij) : Fusie := { partijen := [a, b], verkrijger := .partij 1 }; let bv := p 2 .beslotenVennootschap [1]; let nv := p 2 .naamlozeVennootschap [1]; let m := p 1 .beslotenVennootschap [8]
    let mag (q : Fusiepartij) (bij : Nat) (k : Titel7Meekijker) := (f m q).inzageMeekijker .verkrijger ⟨[], []⟩ q bij k n akte
    mag bv 2 (.inBv (.certificaathouder true)) n = true ∧ mag bv 2 (.inBv (.certificaathouder false)) n = false ∧ mag bv 2 (.inBv (.beperktGerechtigde true false false)) n = true ∧ mag bv 2 (.inBv .bestuurderOfCommissaris) n = false ∧
    mag nv 2 (.certificaathouderNv true) n = true ∧ mag nv 2 (.certificaathouderNv false) n = false ∧ mag bv 2 (.certificaathouderNv true) n = false ∧ mag nv 2 (.inBv (.certificaathouder true)) n = false ∧
    mag bv 2 (.inBv (.certificaathouder true)) (Datum.nr ⟨2026, 7, 1⟩) = false ∧ mag bv 1 (.inBv (.certificaathouder true)) (Datum.nr ⟨2026, 12, 31⟩) = true ∧ mag bv 1 (.inBv (.certificaathouder true)) (Datum.nr ⟨2027, 1, 1⟩) = false ∧
    (f (p 1 .stichting []) bv).inzageMeekijker .verkrijger ⟨[], []⟩ bv 2 (.inBv (.certificaathouder true)) n akte n = true ∧ (f m bv).inzageMeekijker .verkrijger ⟨[], []⟩ { bv with nummer := 7 } 2 (.inBv (.certificaathouder true)) n akte n = false ∧
    (Titel7Inzager.certificaathouderOfVergadergerechtigde).mag (titel7Inzagekring false) n false none n = false := by decide +kernel

/-- **Geeft een moeder de aandelen, dan liggen de stukken ook bij haar, en na de fusie nog zes maanden.** Haar eigen aandeelhouders en certificaathouders kunnen er terecht, en na de fusie ook wie aandeelhouder van de
verdwenen bv was: die heeft nu aandelen in de moeder. Geeft de verkrijger zelf de aandelen, dan is er bij de moeder niets te zien. Ook een advies van de ondernemingsraad ligt daar. -/
theorem art2_333a_lid3_inzage : let n := Datum.nr ⟨2026, 4, 1⟩; let akte := some (Datum.nr ⟨2026, 6, 30⟩); let juli := Datum.nr ⟨2026, 7, 1⟩; let eind := Datum.nr ⟨2026, 12, 31⟩; let f := fusieGroepsvoorbeeld; let g := fusieMoeder .naamlozeVennootschap
    let lid (t : Fusietoekenning) (bij van : Nat) (op : Dag) := f.inzage bij van .lidOfAandeelhouder [] n akte op ((f.groep t).map (·.nummer)); let m : Fusiepartij := fusiePartij 5 .naamlozeVennootschap [4]
    let kijkt (t : Fusietoekenning) (bij : Nat) (k : Titel7Meekijker) := f.inzageMeekijker t ⟨[], []⟩ m bij k n akte
    lid g 5 5 n = true ∧ lid g 5 5 eind = true ∧ lid g 5 5 (eind + 1) = false ∧ lid g 5 2 juli = true ∧ lid g 5 2 (juli - 1) = false ∧ lid g 1 5 juli = true ∧ lid g 1 2 eind = true ∧ lid g 2 2 juli = false ∧ lid g 5 7 juli = false ∧
    lid .verkrijger 5 5 n = false ∧ lid .verkrijger 1 5 juli = false ∧ kijkt g 5 (.certificaathouderNv true) n = true ∧ kijkt g 5 (.certificaathouderNv true) eind = true ∧ kijkt g 5 (.certificaathouderNv false) n = false ∧
    kijkt .verkrijger 5 (.certificaathouderNv true) n = false ∧
    (let advies (t : Fusietoekenning) := f.adviesinzage (.ondernemingsraad [5]) ⟨[], []⟩ m true (n + 9) n 5 5 .lidOfAandeelhouder [] akte eind ((f.groep t).map (·.nummer)); advies g = true ∧ advies .verkrijger = false) := by decide +kernel

/-- **Nieuws na het voorstel gaat ook naar de moeder die de aandelen geeft, en zij licht zelf ook in.** Afzien kan alleen als ook haar aandeelhouders dat willen. -/
theorem art2_333a_lid3_nieuws : let f := fusieGroepsvoorbeeld; let p : Fusiepartij := fusiePartij 2 .beslotenVennootschap [9]; let m : Fusiepartij := fusiePartij 5 .beslotenVennootschap [4]
    let wie (t : Fusietoekenning) (q : Fusiepartij) (i : List Nat) := (f.metGroep t).inTeLichten q i true true true false; let g := fusieMoeder .beslotenVennootschap
    wie g p [] = [.algemeneVergadering, .anderePartij 1, .anderePartij 5] ∧ wie g m [] = [.algemeneVergadering, .anderePartij 1, .anderePartij 2] ∧ wie .verkrijger p [] = [.algemeneVergadering, .anderePartij 1] ∧
    wie g p [5, 9] = [.algemeneVergadering, .anderePartij 1, .anderePartij 5] ∧ wie g p [5, 9, 4] = [] ∧ wie .verkrijger p [5, 9] = [] := by decide

end Wetgeving.BurgerlijkWetboek
