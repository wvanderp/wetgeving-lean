import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Fusie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen

/-!
# Burgerlijk Wetboek Boek 2, titel 7 afdeling 4: splitsing, wie, wat en het voorstel (art. 2:334a–2:334g)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Wat splitsing met fusie deelt, staat in `Herstructurering.lean` en `HerstructureringBesluit.lean`. De gevolgen (art. 2:334j en 2:334o–2:334t) staan in `SplitsingGevolgen.lean`; stukken, verzet, besluit, akte en vernietiging (art. 2:334h, 2:334i,
2:334k–2:334n en 2:334u) in `Splitsingsbesluit.lean`. Een partij is hetzelfde als bij een fusie (`Fusiepartij`).

De beschrijving van het vermogen is de bron voor de rest: wie wat krijgt, of alles overgaat, wat ieder deel waard is, of de splitsende rechtspersoon blijft bestaan, en of het een zuivere splitsing of een afsplitsing is, volgt er allemaal uit.

Afdeling 5 (nv en bv) staat in `SplitsingVennootschap.lean` en `SplitsingVennootschapBesluit.lean`; 5A (over de grens) is nog niet uitgewerkt. Wat art. 2:334e lid 3 daarvan nodig heeft, komt op één plek binnen: `Splitsingsuitkomst`. Een groepsmaatschappij die aandelen toekent, doet hier al mee als partij
(`Splitsing.deelnemers`, art. 2:334ii lid 3).

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:334a lid 2 en 3: een verkrijger krijgt ten minste één vermogensbestanddeel; wie niets krijgt, verkrijgt niet. Andere lezing: ook een leeg deel is een deel.
- Art. 2:334a lid 2 en 3 met 2:334c: gaat alles over op één verkrijger en blijft de splitsende rechtspersoon niet bestaan, dan is het geen zuivere splitsing ("twee of meer") en ook geen afsplitsing ("niet ophoudt te bestaan"). Andere lezing: art. 2:334c volgt pas als er
  een splitsing is, en zegt dus niets over dit geval.
- Art. 2:334a lid 3: een bestaande verkrijger die zelf de enige aandeelhouder van de splitsende bv is, kent geen aandelen toe (art. 2:334e lid 2). Is hij de enige verkrijger, dan is het geen afsplitsing. Andere lezing: genoeg is dat hij aandelen zou moeten toekennen als er andere
  aandeelhouders waren.
- Art. 2:334a lid 3 met 2:334ii: krijgen de aandeelhouders aandelen in een groepsmaatschappij van een verkrijger, dan telt dat als een toekenning "overeenkomstig het bepaalde in deze of de volgende afdeling". Andere lezing (letterlijk): een verkrijger moet het zelf
  doen; dan kan een afsplitsing naar één bestaande bv nooit met art. 2:334ii.
- Art. 2:334c lid 1: het gehele vermogen gaat over als de beschrijving niets bij de splitsende rechtspersoon laat. Iets waarvan niet blijkt wie het krijgt, maakt dat niet anders. Andere lezing: dan gaat niet alles over, en blijft de splitsende rechtspersoon bestaan.
- Art. 2:334d en 2:334t lid 3: wat in de beschrijving is vergeten, telt bij de waarde mee voor wie het volgens art. 2:334s krijgt. De verdeelsleutel van art. 2:334s lid 2 zelf kijkt alleen naar wat de beschrijving toewijst, anders hangt de sleutel van zichzelf af. Andere lezing: alleen de
  beschrijving telt, want meer kende niemand.
- Art. 2:334e lid 1 en lid 3 onder a: de splitsende rechtspersoon mag een deel van de aandelen krijgen naast zijn aandeelhouders, als hij blijft bestaan. Andere lezing: lid 3 onder a noemt alleen "alle aandelen", dus een deel mag niet.
- Art. 2:334e lid 3 onder a en 2:334c lid 2: "voor zover" geldt per verkrijger. Krijgt de splitsende rechtspersoon de aandelen in de ene nieuwe bv, en zijn aandeelhouders die in de andere, dan geldt lid 1 alleen voor die andere. Andere lezing: alle verkrijgers moeten zulke dochters zijn.
- Art. 2:334f lid 2 onder f, g, j en l: is er niemand met een bijzonder recht of voordeel, niemand die iets krijgt of niemand die moet goedkeuren, dan hoeft het voorstel daarover niets te zeggen, net als bij art. 2:312. Andere lezing: het voorstel vermeldt dan dat er niets is.
- Art. 2:334f lid 2 onder d: van iets waarvan de opstellers zelf niet zagen dat het ontbrak, kan het voorstel niet zeggen wie het krijgt; daarvoor is er art. 2:334s. Andere lezing: dan is de beschrijving niet nauwkeurig en het voorstel niet goed.
- Art. 2:334f lid 2 onder e: de waarde hoort bij een dag. Heeft de splitsende rechtspersoon geen jaarrekening of opstelling, dan moet hij er eerst een maken; ook in faillissement, waar art. 2:334g lid 2 niet geldt, telt de laatste die er is. Andere lezing: zonder cijfers vervalt deze vermelding.
- Art. 2:334f lid 4: "Tenzij alle partijen bij de splitsing verenigingen of stichtingen zijn" geldt ook voor de tweede zin ("Voorts …"), zoals bij art. 2:312 lid 4. Andere lezing: de uitzondering staat alleen in de eerste zin.
- Art. 2:334ii lid 3 met 2:334b lid 5 en 6: ook een groepsmaatschappij die aandelen toekent, mag niet insolvent zijn en na ontbinding niets hebben uitgekeerd, want zij "geldt … als partij". Andere lezing: lid 3 somt de artikelen op die voor haar gelden, en art. 2:334b staat daar niet bij.
- Art. 2:334ii lid 3 met 2:334f lid 2 onder d en e en lid 4: het voorstel geeft ook van haar een pro forma rekening, haar bestuur en raad, en de invloed op goodwill en reserves. Een waarde van een deel en een dag voor de cijfers niet: zij krijgt geen deel van het vermogen. Andere lezing: deze gegevens gaan naar hun aard alleen
  over wie vermogen krijgt of houdt.
- Art. 2:334b lid 7: in faillissement rusten "de verplichtingen die … op het bestuur rusten, op de curator": hij stelt op, licht toe en tekent waar anders het bestuur dat doet (`Titel7Ondertekening.bestuur` is dan de lijst van curatoren). Andere lezing: het bestuur tekent mee.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat een splitsing is (art. 2:334a en 2:334c) -/

/-- Wat een vermogensbestanddeel is. -/
@[artikel "2:334f" 2, artikel "2:334t" 2]
inductive Splitsingsinhoud where
  | goed (g : Goed)
  /-- Een verbintenis van de splitsende rechtspersoon. `ondeelbaar`: de prestatie kan niet in stukken (art. 6:6 lid 2). -/
  | schuld (ondeelbaar : Bool)
  deriving DecidableEq, Repr

/-- Een regel uit "de aan de akte van splitsing gehechte beschrijving", of iets wat daarin is vergeten. Rechtspersonen zijn nummers. -/
@[artikel "2:334a" 2, artikel "2:334f" 2, artikel "2:334s" 1]
structure Splitsingsbestanddeel where
  naam : String
  inhoud : Splitsingsinhoud
  /-- Wie het volgens de beschrijving krijgt of houdt. `none`: dat "kan niet worden bepaald". -/
  naar : Option Nat
  /-- De waarde ten tijde van de splitsing; van een schuld het bedrag. -/
  waarde : Nat
  /-- De waarde op de dag van de laatste cijfers (art. 2:334f lid 2 onder e). -/
  waardeInCijfers : Nat
  deriving DecidableEq, Repr

/-- Wie volgens de akte aandelen of een lidmaatschap krijgt bij deze verkrijger. -/
@[artikel "2:334a" 3, artikel "2:334c" 2, artikel "2:334e" 1]
inductive Splitsingstoekenning where
  /-- De leden of aandeelhouders van de splitsende rechtspersoon. -/
  | aanHouders
  /-- De splitsende rechtspersoon zelf krijgt "alle aandelen". Met hun waarde bij de splitsing en op de dag van de cijfers. -/
  | alleAanSplitser (waarde waardeInCijfers : Nat)
  /-- Hij krijgt er een deel van, en zijn leden of aandeelhouders de rest. -/
  | deelsAanSplitser (waarde waardeInCijfers : Nat)
  /-- Art. 2:334ii lid 1: de akte bepaalt dat de aandeelhouders van de splitsende vennootschap aandeelhouder worden van deze groepsmaatschappij van de verkrijger. Zij is ook partij (lid 3, `Splitsing.deelnemers`). -/
  | doorGroepsmaatschappij (partij : Fusiepartij)
  /-- Niemand, zoals bij een stichting. -/
  | geen
  deriving DecidableEq, Repr

/-- Een verkrijger bestond al, of wordt "bij de splitsing … opgericht". -/
@[artikel "2:334a" 3, artikel "2:334a" 4]
inductive Splitsingsverkrijgersoort where
  | bestaand (partij : Fusiepartij)
  | nieuw (nummer : Nat) (vorm : Rechtsvorm)
  deriving DecidableEq, Repr

/-- Een verkrijgende rechtspersoon. -/
@[artikel "2:334a" 2, artikel "2:334a" 3]
structure Splitsingsverkrijger where
  wie : Splitsingsverkrijgersoort
  toekenning : Splitsingstoekenning
  /-- Vanaf deze dag verantwoordt hij de cijfers van zijn deel in zijn eigen jaarrekening (art. 2:334f lid 2 onder i en 2:334q lid 1). -/
  cijfersVanaf : Dag
  deriving DecidableEq, Repr

/-- Het nummer van deze verkrijger. -/
def Splitsingsverkrijger.nummer (v : Splitsingsverkrijger) : Nat := match v.wie with
  | .bestaand p => p.nummer
  | .nieuw n _ => n

/-- Zijn rechtsvorm. -/
def Splitsingsverkrijger.vorm (v : Splitsingsverkrijger) : Rechtsvorm := match v.wie with
  | .bestaand p => p.vorm
  | .nieuw _ vorm => vorm

/-- Hij wordt bij de splitsing opgericht. -/
@[artikel "2:334a" 3, artikel "2:334b" 2]
def Splitsingsverkrijger.opgericht (v : Splitsingsverkrijger) : Bool := match v.wie with
  | .bestaand _ => false
  | .nieuw _ _ => true

/-- De splitsende rechtspersoon krijgt alle aandelen in deze verkrijger. -/
@[artikel "2:334b" 4, artikel "2:334c" 2]
def Splitsingsverkrijger.alleAandelenNaarSplitser (v : Splitsingsverkrijger) : Bool := match v.toekenning with
  | .alleAanSplitser _ _ => true
  | .aanHouders | .deelsAanSplitser _ _ | .doorGroepsmaatschappij _ | .geen => false

/-- Hij kent lidmaatschapsrechten of aandelen toe "aan de leden of aan aandeelhouders van de splitsende rechtspersoon", zelf of door een groepsmaatschappij (art. 2:334ii). -/
@[artikel "2:334a" 3]
def Splitsingsverkrijger.kentToeAanHouders (v : Splitsingsverkrijger) : Bool := match v.toekenning with
  | .aanHouders | .deelsAanSplitser _ _ | .doorGroepsmaatschappij _ => true
  | .alleAanSplitser _ _ | .geen => false

/-- De waarde van de aandelen in deze verkrijger die de splitsende rechtspersoon krijgt. -/
@[artikel "2:334d", artikel "2:334f" 2]
def Splitsingsverkrijger.waardeVoorSplitser (v : Splitsingsverkrijger) (inCijfers : Bool) : Nat := match v.toekenning with
  | .alleAanSplitser w c | .deelsAanSplitser w c => if inCijfers then c else w
  | .aanHouders | .doorGroepsmaatschappij _ | .geen => 0

/-- Art. 2:334c lid 2, 2:334e lid 3 onder a en 2:334b lid 7: "een bij de splitsing opgerichte naamloze of besloten vennootschap", waarvan de splitsende rechtspersoon alle aandelen krijgt. -/
@[artikel "2:334c" 2, artikel "2:334e" 3, artikel "2:334b" 7]
def Splitsingsverkrijger.nieuweDochter (v : Splitsingsverkrijger) : Bool := v.opgericht && titel7NvOfBv v.vorm && v.alleAandelenNaarSplitser

/-- Een (voorgenomen) splitsing. -/
@[artikel "2:334a" 1, artikel "2:334a" 2, artikel "2:334a" 3]
structure Splitsing where
  /-- De splitsende rechtspersoon. -/
  splitser : Fusiepartij
  verkrijgers : List Splitsingsverkrijger
  beschrijving : List Splitsingsbestanddeel
  deriving DecidableEq, Repr

/-- De nummers van de verkrijgers. -/
def Splitsing.ontvangers (s : Splitsing) : List Nat := s.verkrijgers.map (·.nummer)

/-- Art. 2:334a lid 4: partij is "de splitsende rechtspersoon alsmede elke verkrijgende rechtspersoon, met uitzondering van rechtspersonen die bij de splitsing worden opgericht". -/
@[artikel "2:334a" 4]
def Splitsing.partijen (s : Splitsing) : List Fusiepartij :=
  s.splitser :: s.verkrijgers.filterMap fun v => match v.wie with
    | .bestaand p => some p
    | .nieuw _ _ => none

/-- De groepsmaatschappij die in de plaats van deze verkrijger de aandelen toekent, als die er is. -/
@[artikel "2:334ii" 1]
def Splitsingsverkrijger.groep (v : Splitsingsverkrijger) : Option Fusiepartij := match v.toekenning with
  | .doorGroepsmaatschappij g => some g
  | .aanHouders | .alleAanSplitser _ _ | .deelsAanSplitser _ _ | .geen => none

/-- Art. 2:334ii lid 3, eerste zin: de groepsmaatschappijen die aandelen toekennen en niet al zelf partij zijn. -/
@[artikel "2:334ii" 3]
def Splitsing.groepen (s : Splitsing) : List Fusiepartij := (s.verkrijgers.filterMap (·.groep)).eraseDups.filter fun g => !s.partijen.any (·.nummer == g.nummer)

/-- Art. 2:334a lid 4 met 2:334ii lid 3: ieder die als partij aan de splitsing meedoet: de partijen, en de groepsmaatschappij die aandelen toekent: zij "geldt naast de verkrijgende vennootschap als partij bij de splitsing". Voor verzet (art. 2:334k en 2:334l), oude schulden en de vraag wie vermogen krijgt,
telt zij niet mee; daar staat `Splitsing.partijen`. -/
@[artikel "2:334a" 4, artikel "2:334ii" 3]
def Splitsing.deelnemers (s : Splitsing) : List Fusiepartij := s.partijen ++ s.groepen

/-- Art. 2:334c lid 1: "het gehele vermogen van de splitsende rechtspersoon" gaat over: niets is volgens de beschrijving voor hemzelf. -/
@[artikel "2:334c" 1, artikel "2:334f" 2]
def Splitsing.allesGaatOver (s : Splitsing) : Bool := s.beschrijving.all (·.naar != some s.splitser.nummer)

/-- Art. 2:334c lid 1 en 2: de splitsende rechtspersoon houdt op te bestaan: alles gaat over, en hij krijgt niet alle aandelen in "ten minste een" nieuwe nv of bv. -/
@[artikel "2:334c" 1, artikel "2:334c" 2]
def Splitsing.houdtOp (s : Splitsing) : Bool := s.allesGaatOver && !s.verkrijgers.any (·.nieuweDochter)

/-- De rechtspersonen die er na de splitsing zijn: de verkrijgers, en "de voortbestaande gesplitste rechtspersoon". -/
@[artikel "2:334c" 1, artikel "2:334t" 1]
def Splitsing.overgebleven (s : Splitsing) : List Nat := s.ontvangers ++ if s.houdtOp then [] else [s.splitser.nummer]

/-- De twee soorten splitsing (art. 2:334a lid 1). -/
@[artikel "2:334a" 1]
inductive Splitsingssoort where
  | zuiver | afsplitsing
  deriving DecidableEq, Repr

/-- Art. 2:334a lid 1–3: wat voor splitsing dit is. Zuiver: de splitsende rechtspersoon houdt op te bestaan, en "twee of meer andere rechtspersonen" verkrijgen. Afsplitsing: hij blijft, en van "een of meer" verkrijgers geeft "ten minste één" zijn leden of aandeelhouders een
lidmaatschap of aandelen, of wordt "ten minste één" opgericht. `none`: dit is geen splitsing. -/
@[artikel "2:334a" 1, artikel "2:334a" 2, artikel "2:334a" 3]
def Splitsing.soort (s : Splitsing) : Option Splitsingssoort :=
  let nummers := s.splitser.nummer :: s.ontvangers
  if !decide nummers.Nodup || !s.ontvangers.all (fun n => s.beschrijving.any (·.naar == some n)) || !s.beschrijving.all (·.naar.all nummers.contains) then none
  else if s.houdtOp then (if 2 ≤ s.verkrijgers.length then some .zuiver else none)
  else if s.verkrijgers.any fun v => v.kentToeAanHouders || v.opgericht then some .afsplitsing else none

/-- Voor voorbeelden: een pand van 100. -/
def splitsingPand (naar : Option Nat) : Splitsingsbestanddeel := { naam := "pand", inhoud := .goed (.zaak { gebouwOfWerk := true, duurzaamRechtstreeksVerenigd := true } false), naar, waarde := 100, waardeInCijfers := 90 }

/-- Een voorraad van 50. -/
def splitsingVoorraad (naar : Option Nat) : Splitsingsbestanddeel := { naam := "voorraad", inhoud := .goed (.zaak {} false), naar, waarde := 50, waardeInCijfers := 60 }

/-- Een lening van 70. -/
def splitsingLening (naar : Option Nat) : Splitsingsbestanddeel := { naam := "lening", inhoud := .schuld false, naar, waarde := 70, waardeInCijfers := 80 }

/-- Een nieuwe rechtspersoon die de cijfers vanaf 1 januari 2026 verantwoordt. -/
def splitsingNieuw (nummer : Nat) (vorm : Rechtsvorm) (toekenning : Splitsingstoekenning) : Splitsingsverkrijger := { wie := .nieuw nummer vorm, toekenning, cijfersVanaf := Datum.nr ⟨2026, 1, 1⟩ }

/-- Een verkrijger die al bestond. -/
def splitsingBestaand (nummer : Nat) (vorm : Rechtsvorm) (houders : List Nat) (toekenning : Splitsingstoekenning) : Splitsingsverkrijger :=
  { wie := .bestaand (fusiePartij nummer vorm houders), toekenning, cijfersVanaf := Datum.nr ⟨2026, 1, 1⟩ }

/-- Bv 1, van persoon 9, splitst zich in twee nieuwe bv's: het pand en de lening gaan naar 2, de voorraad naar 3. Persoon 9 krijgt de aandelen in allebei. -/
def splitsingZuiver : Splitsing :=
  { splitser := fusiePartij 1 .beslotenVennootschap [9], verkrijgers := [splitsingNieuw 2 .beslotenVennootschap .aanHouders, splitsingNieuw 3 .beslotenVennootschap .aanHouders]
    beschrijving := [splitsingPand (some 2), splitsingLening (some 2), splitsingVoorraad (some 3)] }

/-- Bv 1, van persoon 9, brengt haar pand en lening onder in een nieuwe dochter, bv 2, en houdt de voorraad. -/
def splitsingUitzakking : Splitsing :=
  { splitser := fusiePartij 1 .beslotenVennootschap [9], verkrijgers := [splitsingNieuw 2 .beslotenVennootschap (.alleAanSplitser 30 10)]
    beschrijving := [splitsingPand (some 2), splitsingLening (some 2), splitsingVoorraad (some 1)] }

/-- **Een zuivere splitsing vraagt twee ontvangers, een afsplitsing één.** Gaat alles naar één andere bv, dan is het geen van beide. Houdt de bv iets over, dan blijft zij bestaan en is het een afsplitsing. Een bestaande verkrijger die geen aandelen toekent, maakt geen afsplitsing; een
nieuwe altijd. Geeft een groepsmaatschappij de aandelen, dan is het er ook een. Wie zelf splitst, kan niet ook verkrijgen, en wie niets krijgt of niet meedoet, telt niet. -/
theorem art2_334a_soorten : let z := splitsingZuiver; let bv := Rechtsvorm.beslotenVennootschap; let met (vs : List Splitsingsverkrijger) (bs : List Splitsingsbestanddeel) := ({ z with verkrijgers := vs, beschrijving := bs } : Splitsing).soort
    let n (i : Nat) := splitsingNieuw i bv .aanHouders; let b (t : Splitsingstoekenning) := splitsingBestaand 2 bv [8] t
    z.soort = some .zuiver ∧ splitsingUitzakking.soort = some .afsplitsing ∧ met [n 2] [splitsingPand (some 2)] = none ∧ met [n 2] [splitsingPand (some 2), splitsingVoorraad (some 1)] = some .afsplitsing ∧
    met z.verkrijgers (splitsingPand (some 1) :: z.beschrijving) = some .afsplitsing ∧
    met [b .aanHouders] [splitsingPand (some 2), splitsingVoorraad (some 1)] = some .afsplitsing ∧ met [b .geen] [splitsingPand (some 2), splitsingVoorraad (some 1)] = none ∧ met [splitsingNieuw 2 .stichting .geen] [splitsingPand (some 2), splitsingVoorraad (some 1)] = some .afsplitsing ∧
    met [b .geen, n 3] [splitsingPand (some 2), splitsingVoorraad (some 3), splitsingLening (some 1)] = some .afsplitsing ∧ met [b (.deelsAanSplitser 5 5)] [splitsingPand (some 2), splitsingVoorraad (some 1)] = some .afsplitsing ∧
    met [n 2, n 3] [splitsingPand (some 2)] = none ∧ met [n 2, n 3] [splitsingPand (some 2), splitsingVoorraad (some 3), splitsingLening (some 4)] = none ∧ met [n 2, n 2] [splitsingPand (some 2)] = none ∧ met [n 2, n 1] [splitsingPand (some 2), splitsingVoorraad (some 1)] = none ∧
    met [b (.doorGroepsmaatschappij (fusiePartij 5 bv [4]))] [splitsingPand (some 2), splitsingVoorraad (some 1)] = some .afsplitsing ∧ met [n 2, n 3] [splitsingPand (some 2), splitsingVoorraad (some 3), splitsingLening none] = some .zuiver ∧ met [] [splitsingPand (some 1)] = none := by decide

/-- **De bv die alles in nieuwe dochters onderbrengt, blijft bestaan als lege houdster.** Eén dochter is genoeg, ook als haar aandeelhouders de aandelen in de andere nieuwe bv krijgen. Krijgt zij maar een deel van de aandelen, of is de dochter een bestaande bv, dan houdt zij op. -/
theorem art2_334c_houdster : let bs := [splitsingPand (some 2), splitsingVoorraad (some 3)]; let bv := Rechtsvorm.beslotenVennootschap; let alle := Splitsingstoekenning.alleAanSplitser 100 90; let op (vs : List Splitsingsverkrijger) := ({ splitsingZuiver with verkrijgers := vs, beschrijving := bs } : Splitsing).houdtOp
    let n (i : Nat) (v : Rechtsvorm) (t : Splitsingstoekenning) := splitsingNieuw i v t
    op [n 2 bv .aanHouders, n 3 bv .aanHouders] = true ∧ op [n 2 bv alle, n 3 bv alle] = false ∧ op [n 2 bv alle, n 3 bv .aanHouders] = false ∧ op [n 2 .naamlozeVennootschap alle, n 3 bv .aanHouders] = false ∧
    op [n 2 bv (.deelsAanSplitser 50 45), n 3 bv .aanHouders] = true ∧ op [splitsingBestaand 2 bv [8] alle, n 3 bv .aanHouders] = true ∧ op [n 2 .vereniging alle, n 3 bv .aanHouders] = true ∧
    splitsingUitzakking.houdtOp = false ∧ splitsingZuiver.overgebleven = [2, 3] ∧ splitsingUitzakking.overgebleven = [2, 1] := by decide

/-- **De soort volgt uit wat er met de splitsende rechtspersoon gebeurt.** Is het een zuivere splitsing, dan houdt hij op te bestaan; is het een afsplitsing, dan blijft hij. -/
theorem art2_334a_334c_soort (s : Splitsing) : (s.soort = some .zuiver → s.houdtOp = true ∧ 2 ≤ s.verkrijgers.length) ∧ (s.soort = some .afsplitsing → s.houdtOp = false) := by
  constructor <;> intro h <;> simp only [Splitsing.soort] at h <;> (repeat' split at h) <;> simp_all

/-- **Een nieuwe bv is geen partij, een bestaande wel.** Bij een splitsing in twee nieuwe bv's is er dus maar één partij, terwijl een fusie er altijd twee heeft (art. 2:309). -/
theorem art2_334a_lid4_partij : let g := { splitsingZuiver with verkrijgers := [splitsingBestaand 2 .beslotenVennootschap [8] .aanHouders, splitsingNieuw 3 .beslotenVennootschap .aanHouders] }
    splitsingZuiver.partijen.map (·.nummer) = [1] ∧ g.partijen.map (·.nummer) = [1, 2] ∧ art2_309_isFusie { partijen := splitsingZuiver.partijen, verkrijger := .nieuw 2 .beslotenVennootschap } = false := by decide

/-! ## Wie zich mag splitsen, en waarin (art. 2:334b) -/

/-- Art. 2:334b lid 1–4: deze verkrijger heeft een passende rechtsvorm: dezelfde als de splitsende rechtspersoon (nv en bv tellen als dezelfde), of hij is een nieuwe nv of bv waarvan een "vereniging, coöperatie, onderlinge waarborgmaatschappij of stichting" bij de splitsing "alle aandelen verkrijgt". -/
@[artikel "2:334b" 1, artikel "2:334b" 2, artikel "2:334b" 3, artikel "2:334b" 4]
def Splitsing.vormPast (s : Splitsing) (v : Splitsingsverkrijger) : Bool :=
  s.splitser.vorm.zelfdeInTitel7 v.vorm || ([Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij, .stichting].contains s.splitser.vorm && v.nieuweDochter)

/-- Art. 2:334b lid 7, eerste zin: "alle verkrijgende rechtspersonen" zijn nieuwe nv's of bv's, en de splitsende rechtspersoon wordt "daarvan … enig aandeelhouder". -/
@[artikel "2:334b" 7]
def Splitsing.alleenNieuweDochters (s : Splitsing) : Bool := !s.verkrijgers.isEmpty && s.verkrijgers.all (·.nieuweDochter)

/-- De splitsende rechtspersoon is failliet: dan gelden de uitzonderingen van art. 2:334b lid 7, derde zin. -/
@[artikel "2:334b" 7]
def Splitsing.inFaillissement (s : Splitsing) : Bool := s.splitser.toestand.insolventie == .faillissement

/-- Hij heeft surseance van betaling. -/
@[artikel "2:334b" 7]
def Splitsing.inSurseance (s : Splitsing) : Bool := s.splitser.toestand.insolventie == .surseance

/-- Art. 2:334b lid 5, 6 en 7: geen partij heeft na haar ontbinding al een uitkering gedaan, en geen partij is insolvent, behalve de splitsende rechtspersoon als hij alles in nieuwe dochters onderbrengt. -/
@[artikel "2:334b" 5, artikel "2:334b" 6, artikel "2:334b" 7]
def Splitsing.toestandMag (s : Splitsing) : Bool :=
  s.deelnemers.all fun p => !p.toestand.uitgekeerdNaOntbinding && (!p.toestand.insolvent || (p.nummer == s.splitser.nummer && s.alleenNieuweDochters))

/-- **Een vereniging kan zich in verenigingen splitsen, of haar bedrijf in een eigen bv onderbrengen.** Krijgen haar leden de aandelen, krijgt zij maar een deel, of bestond de bv al, dan mag dat niet. Een bv kan geen stichting oprichten, wel een nv. -/
theorem art2_334b_lid1_4_vormen : let p (a : Rechtsvorm) (v : Splitsingsverkrijger) := ({ splitsingUitzakking with splitser := fusiePartij 1 a [9] } : Splitsing).vormPast v; let alle := Splitsingstoekenning.alleAanSplitser 30 10; let bv := Rechtsvorm.beslotenVennootschap; let nv := Rechtsvorm.naamlozeVennootschap
    let metLeden := [Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij, .stichting]
    metLeden.all (fun a => p a (splitsingNieuw 2 bv alle) && p a (splitsingNieuw 2 nv alle) && !p a (splitsingNieuw 2 bv .aanHouders) && !p a (splitsingNieuw 2 bv (.deelsAanSplitser 20 5)) && !p a (splitsingBestaand 2 bv [] alle) && p a (splitsingNieuw 2 a .aanHouders) && p a (splitsingBestaand 2 a [] .aanHouders)) = true ∧
    p bv (splitsingNieuw 2 nv .aanHouders) = true ∧ p nv (splitsingBestaand 2 bv [8] .aanHouders) = true ∧ p bv (splitsingNieuw 2 .stichting .geen) = false ∧ p .vereniging (splitsingNieuw 2 .cooperatie .aanHouders) = false ∧ p .vereniging (splitsingNieuw 2 .stichting alle) = false := by decide

/-- **Een failliete bv kan niet fuseren, maar haar bedrijf wel in een nieuwe dochter onderbrengen.** Zo kan de curator het verkopen. Krijgen haar aandeelhouders de aandelen, of doet er ook een bestaande bv mee, dan mag het niet. Een verkrijger die failliet is, kan nooit, en wie na ontbinding al
heeft uitgekeerd ook niet. -/
theorem art2_334b_lid5_7_failliet : let u := splitsingUitzakking; let bv := Rechtsvorm.beslotenVennootschap; let alle := Splitsingstoekenning.alleAanSplitser 30 10; let t (x : Titel7Toestand) (vs : List Splitsingsverkrijger) := ({ u with splitser := { u.splitser with toestand := x }, verkrijgers := vs } : Splitsing).toestandMag
    let f : Titel7Toestand := { insolventie := .faillissement }; let uit : Titel7Toestand := { ontbonden := true, uitkeringUitVereffening := true }; let oud (x : Titel7Toestand) : Splitsingsverkrijger := { splitsingNieuw 2 bv .aanHouders with wie := .bestaand { fusiePartij 2 bv [8] with toestand := x } }
    t f u.verkrijgers = true ∧ t { insolventie := .surseance } u.verkrijgers = true ∧ t f [splitsingNieuw 2 bv .aanHouders] = false ∧ t f [splitsingNieuw 2 bv alle, oud {}] = false ∧ t f [] = false ∧
    t uit u.verkrijgers = false ∧ t { ontbonden := true } u.verkrijgers = true ∧ t {} [oud {}] = true ∧ t {} [oud f] = false ∧ t {} [oud uit] = false ∧
    ({ fusieVoorbeeld with partijen := [{ fusiePartij 1 bv [8] with toestand := f }, fusiePartij 2 bv [9]] } : Fusie).toegestaan = false := by decide

/-! ## Geen lege huls met schulden (art. 2:334d) -/

/-- De waarde met een teken: een schuld telt negatief. -/
@[artikel "2:334d", artikel "2:334f" 2]
def Splitsingsbestanddeel.telling (b : Splitsingsbestanddeel) (inCijfers : Bool) : Int :=
  let w : Int := if inCijfers then b.waardeInCijfers else b.waarde
  match b.inhoud with
  | .goed _ => w
  | .schuld _ => -w

/-- De waarde van het deel dat rechtspersoon `n` krijgt of houdt: goederen min schulden. `inCijfers`: op de dag van de laatste cijfers (art. 2:334f lid 2 onder e), anders ten tijde van de splitsing. Alleen wat de beschrijving toewijst:
dat is wat het voorstel kan vermelden, en de verdeelsleutel van art. 2:334s lid 2. Met wat is vergeten: `Splitsing.waardeNa`. -/
@[artikel "2:334f" 2, artikel "2:334s" 2]
def Splitsing.waardeVan (s : Splitsing) (n : Nat) (inCijfers : Bool) : Int := ((s.beschrijving.filter (·.naar == some n)).map (·.telling inCijfers)).sum

/-- Art. 2:334s lid 1–3: van wie dit vermogensbestanddeel na de splitsing is: van wie de beschrijving aanwijst. Blijkt dat er niet uit, dan is het van alle verkrijgers samen als het gehele vermogen overging, en anders van de gesplitste rechtspersoon. -/
@[artikel "2:334s" 1, artikel "2:334s" 2, artikel "2:334s" 3]
def Splitsing.rechthebbenden (s : Splitsing) (b : Splitsingsbestanddeel) : List Nat := match b.naar with
  | some n => [n]
  | none => if s.allesGaatOver then s.ontvangers else [s.splitser.nummer]

/-- Art. 2:334s lid 2, tweede zin: in hoeveel delen een vergeten bestanddeel uiteenvalt: de waarden van wat alle verkrijgers volgens de beschrijving krijgen, bij elkaar. Een deel dat niets waard is, telt als nul. Nooit nul, om te kunnen delen. -/
@[artikel "2:334s" 2]
def Splitsing.geheel (s : Splitsing) : Nat := max 1 (s.ontvangers.map fun m => (s.waardeVan m false).toNat).sum

/-- Art. 2:334s lid 2, tweede zin: hoeveel van die delen rechtspersoon `n` aangaan: alle als het bestanddeel van hem alleen is, en bij een vergeten bestanddeel "naar evenredigheid van de waarde van het deel van het vermogen … dat hij verkrijgt". -/
@[artikel "2:334s" 2]
def Splitsing.deelVan (s : Splitsing) (b : Splitsingsbestanddeel) (n : Nat) : Nat := match b.naar with
  | some m => if m == n then s.geheel else 0
  | none => if s.allesGaatOver then (if s.ontvangers.contains n then (s.waardeVan n false).toNat else 0) else if n == s.splitser.nummer then s.geheel else 0

/-- Art. 2:334s lid 2, tweede zin: hoeveel van `bedrag` rechtspersoon `n` toekomt, in hele centen naar beneden. Samen is dat bij een vergeten bestanddeel dus soms een paar centen te weinig, nooit te veel. Waar het samen genoeg moet zijn, is er `Splitsing.aandeelNaarBoven`. -/
@[artikel "2:334s" 2]
def Splitsing.aandeelVan (s : Splitsing) (b : Splitsingsbestanddeel) (n bedrag : Nat) : Nat := bedrag * s.deelVan b n / s.geheel

/-- Hetzelfde aandeel in hele centen naar boven, voor wat hij ten minste moet dragen of vormen: een schuld (art. 2:334d) of een reserve (art. 2:334q lid 4). -/
@[artikel "2:334s" 2, artikel "2:334q" 4]
def Splitsing.aandeelNaarBoven (s : Splitsing) (b : Splitsingsbestanddeel) (n bedrag : Nat) : Nat := (bedrag * s.deelVan b n + s.geheel - 1) / s.geheel

/-- Art. 2:334d en 2:334t lid 3: de waarde van alles wat rechtspersoon `n` bij de splitsing "heeft verkregen of behouden": goederen min schulden, met zijn deel van wat in de beschrijving is vergeten (art. 2:334s). -/
@[artikel "2:334d", artikel "2:334t" 3, artikel "2:334s" 2, artikel "2:334s" 3]
def Splitsing.waardeNa (s : Splitsing) (n : Nat) : Int := (s.beschrijving.map fun b => match b.inhoud with
  | .goed _ => (s.aandeelVan b n b.waarde : Int)
  | .schuld _ => -(s.aandeelNaarBoven b n b.waarde : Int)).sum

/-- **Is er niets vergeten, dan is de waarde van een deel gewoon de som van wat de beschrijving toewijst.** -/
theorem art2_334s_nietsVergeten (s : Splitsing) (n : Nat) (h : ∀ b ∈ s.beschrijving, b.naar ≠ none) : s.waardeNa n = s.waardeVan n false := by
  have hg : 0 < s.geheel := by simp only [Splitsing.geheel]; omega
  have een (b : Splitsingsbestanddeel) (hb : b.naar ≠ none) (w : Nat) : s.aandeelVan b n w = (if b.naar == some n then w else 0) ∧ s.aandeelNaarBoven b n w = (if b.naar == some n then w else 0) := by
    cases hm : b.naar with
    | none => exact absurd hm hb
    | some m =>
      by_cases e : m = n
      · subst e
        have h1 : (w * s.geheel + s.geheel - 1) / s.geheel = w := by
          rw [show w * s.geheel + s.geheel - 1 = (s.geheel - 1) + w * s.geheel by omega, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt (by omega)]; omega
        simp [Splitsing.aandeelVan, Splitsing.aandeelNaarBoven, Splitsing.deelVan, hm, Nat.mul_div_cancel _ hg, h1]
      · have h1 : (s.geheel - 1) / s.geheel = 0 := Nat.div_eq_of_lt (by omega)
        simp [Splitsing.aandeelVan, Splitsing.aandeelNaarBoven, Splitsing.deelVan, hm, e, h1]
  simp only [Splitsing.waardeNa, Splitsing.waardeVan]
  generalize s.beschrijving = bs at h
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨h1, h2⟩ := een b (h b List.mem_cons_self) b.waarde
    rw [List.map_cons, List.sum_cons, ih]
    cases hi : b.inhoud <;> cases hc : (b.naar == some n) <;> simp [hc, h1, h2, Splitsingsbestanddeel.telling, hi]

/-- De waarde van alle aandelen in verkrijgers die de splitsende rechtspersoon bij de splitsing krijgt. -/
@[artikel "2:334d"]
def Splitsing.waardeAandelen (s : Splitsing) (inCijfers : Bool) : Nat := (s.verkrijgers.map (·.waardeVoorSplitser inCijfers)).sum

/-- Art. 2:334d: "Behalve voor zover de verkrijgende rechtspersonen naamloze of besloten vennootschappen zijn", is elk verkregen deel "ten minste nul" waard; en is de splitsende rechtspersoon zelf geen nv of bv, dan geldt dat ook voor wat hij houdt, "vermeerderd met de waarde van aandelen" die hij krijgt. Die tweede
zin geldt niet in faillissement of surseance (art. 2:334b lid 7). Wat is vergeten, telt mee bij wie het krijgt. -/
@[artikel "2:334d", artikel "2:334b" 7]
def Splitsing.waardenMogen (s : Splitsing) : Bool :=
  s.verkrijgers.all (fun v => titel7NvOfBv v.vorm || decide (0 ≤ s.waardeNa v.nummer)) &&
    (titel7NvOfBv s.splitser.vorm || s.splitser.toestand.insolvent || s.houdtOp || decide (0 ≤ s.waardeNa s.splitser.nummer + s.waardeAandelen false))

/-- **Een stichting kan haar schulden niet in een lege nieuwe stichting achterlaten, een bv voor dit artikel wel.** Een deel van precies nul mag. De waarde op de dag van de splitsing telt, niet die in de cijfers. Houdt de stichting alleen schulden over maar krijgt zij aandelen die genoeg waard zijn, dan mag het. In
faillissement geldt de eis voor haar eigen deel niet. Een rechtspersoon die ophoudt te bestaan, houdt niets. -/
theorem art2_334d_huls : let sch (naar w c : Nat) : Splitsingsbestanddeel := { naam := "schuld", inhoud := .schuld false, naar := some naar, waarde := w, waardeInCijfers := c }; let bv := Rechtsvorm.beslotenVennootschap
    let m (a : Rechtsvorm) (t : Titel7Toestand) (v : Splitsingsverkrijger) (bs : List Splitsingsbestanddeel) := ({ splitser := { fusiePartij 1 a [] with toestand := t }, verkrijgers := [v], beschrijving := bs } : Splitsing).waardenMogen
    let st := splitsingNieuw 2 .stichting .geen; let d (w : Nat) := splitsingNieuw 2 bv (.alleAanSplitser w 0)
    m .stichting {} st [splitsingVoorraad (some 2), sch 2 50 0, splitsingPand (some 1)] = true ∧ m .stichting {} st [splitsingVoorraad (some 2), sch 2 51 0, splitsingPand (some 1)] = false ∧ m bv {} (splitsingNieuw 2 bv .aanHouders) [splitsingVoorraad (some 2), sch 2 51 0, splitsingPand (some 1)] = true ∧
    m .stichting {} (d 40) [splitsingPand (some 2), sch 1 40 0] = true ∧ m .stichting {} (d 39) [splitsingPand (some 2), sch 1 40 0] = false ∧ m bv {} (d 39) [splitsingPand (some 2), sch 1 40 0] = true ∧
    m .stichting { insolventie := .faillissement } (d 39) [splitsingPand (some 2), sch 1 40 0] = true ∧ m .stichting { insolventie := .surseance } (d 39) [splitsingPand (some 2), sch 1 40 0] = true ∧
    m .stichting {} st [splitsingPand (some 2), sch 1 1 0] = false ∧ splitsingZuiver.waardeVan 2 false = 30 ∧ splitsingZuiver.waardeVan 2 true = 10 ∧ splitsingZuiver.waardeVan 3 false = 50 := by decide

/-- **Een vergeten pand redt de splitsing, en een vergeten schuld houdt haar tegen.** Houdt een stichting alleen een lening van 70, dan mag dat niet; was er ook een pand van 100 vergeten, dan is dat van haar en mag het wel. Bij een vergeten lening gaat het andersom. Gaat alles over, dan deelt elke
verkrijger naar wat hij kreeg, en telt zijn deel van een vergeten schuld in hele centen naar boven. -/
theorem art2_334d_vergeten : let st := splitsingNieuw 2 .stichting .geen; let s (bs : List Splitsingsbestanddeel) : Splitsing := { splitser := fusiePartij 1 .stichting [], verkrijgers := [st], beschrijving := bs }; let schuld (naar : Option Nat) (w : Nat) := { splitsingLening naar with waarde := w }
    let twee (w : Nat) : Splitsing := { splitser := fusiePartij 1 .stichting [], verkrijgers := [st, splitsingNieuw 3 .stichting .geen], beschrijving := [splitsingPand (some 2), splitsingVoorraad (some 3), schuld none w] }
    (s [splitsingVoorraad (some 2), splitsingLening (some 1)]).waardenMogen = false ∧ (s [splitsingVoorraad (some 2), splitsingLening (some 1), splitsingPand none]).waardenMogen = true ∧ (s [splitsingVoorraad (some 2), splitsingLening (some 1), splitsingPand none]).waardeNa 1 = 30 ∧
    (s [splitsingPand (some 2), splitsingVoorraad (some 1)]).waardenMogen = true ∧ (s [splitsingPand (some 2), splitsingVoorraad (some 1), splitsingLening none]).waardenMogen = false ∧
    (twee 150).waardenMogen = true ∧ (twee 151).waardenMogen = false ∧ (twee 100).waardeNa 2 = 33 ∧ (twee 100).waardeNa 3 = 16 := by decide +kernel

/-! ## De leden en aandeelhouders (art. 2:334e) -/

/-- De uitkomst van artikelen uit afdeling 5 en 5A voor één houder. Dit is de enige plek waar die artikelen hier binnenkomen. Niemand vult dit stil in: voor een gewoon geval is er `splitsingGewoneUitkomst`. -/
@[artikel "2:334e" 3]
structure Splitsingsuitkomst where
  /-- Art. 2:334cc: bij een zuivere splitsing bepaalt de akte van welke verkrijgers hij aandeelhouder wordt. `none`: zij bepaalt niets. -/
  alleenBij334cc : Option (List Nat)
  /-- Art. 2:334ee1 is van toepassing: hij vroeg schadeloosstelling voor zijn winstrecht- of stemrechtloze aandelen. -/
  schadeloos334ee1 : Bool
  /-- Art. 2:334qq lid 1 is van toepassing: de verkrijgers "naar het recht van een andere lidstaat" waarvan hij geen aandelen krijgt, omdat hij om schadeloosstelling vroeg. Van de andere verkrijgers krijgt hij die wel, en zijn oude aandelen vervallen niet. -/
  uitgetreden334qq : List Nat
  deriving DecidableEq, Repr

/-- Geen van de bijzondere gevallen. -/
def splitsingGewoneUitkomst : Splitsingsuitkomst := { alleenBij334cc := none, schadeloos334ee1 := false, uitgetreden334qq := [] }

/-- Een belang van één lid of aandeelhouder in de splitsende rechtspersoon. Houdt hij aandelen op verschillende manieren, dan heeft hij er meer. -/
@[artikel "2:334e" 1]
structure Splitsingsbelang where
  houder : Nat
  houding : Aandeelhouding
  /-- Het aantal aandelen. `none`: een lidmaatschap, of het aantal is niet opgegeven. -/
  aandelen : Option Nat
  /-- De ruilverhouding per verkrijger: zoveel nieuwe aandelen voor zoveel oude. -/
  ruil : List (Nat × (Nat × Nat))
  uitkomst : Splitsingsuitkomst
  deriving DecidableEq, Repr

/-- Een gewoon belang voor eigen rekening. -/
def splitsingBelang (houder : Nat) : Splitsingsbelang := { houder, houding := .eigenRekening, aandelen := none, ruil := [], uitkomst := splitsingGewoneUitkomst }

/-- Art. 2:334e lid 2: voor deze aandelen komen geen aandelen in deze verkrijger in de plaats: zij worden gehouden "door of voor rekening van die verkrijgende vennootschap of door of voor rekening van de splitsende vennootschap". Alleen als beide vennootschap zijn. -/
@[artikel "2:334e" 2]
def Splitsing.eigenAandeel (s : Splitsing) (b : Splitsingsbelang) (v : Splitsingsverkrijger) : Bool :=
  titel7NvOfBv s.splitser.vorm && titel7NvOfBv v.vorm && titel7AandeelVervalt [v.nummer, s.splitser.nummer] b.houder b.houding

/-- Art. 2:334e lid 3 onder c: "krachtens de ruilverhouding" heeft deze houder "zelfs geen recht … op een enkel aandeel" in deze verkrijger. Al zijn aandelen met dezelfde ruilverhouding tellen samen (`bekend`), behalve die waarvoor hij hoe dan ook niets krijgt. Is een aantal niet opgegeven, dan
is niet te zeggen dat het te weinig is. -/
@[artikel "2:334e" 3]
def Splitsing.teWeinigVoorEen (s : Splitsing) (bekend : List Splitsingsbelang) (b : Splitsingsbelang) (v : Splitsingsverkrijger) : Bool :=
  let samen := b :: (bekend.erase b).filter fun x => x.houder == b.houder && x.ruil.lookup v.nummer == b.ruil.lookup v.nummer && !s.eigenAandeel x v && !x.uitkomst.schadeloos334ee1 && !x.uitkomst.uitgetreden334qq.contains v.nummer
  (b.ruil.lookup v.nummer).any fun (nieuw, oud) => samen.all (·.aandelen.isSome) && decide ((samen.filterMap (·.aandelen)).sum * nieuw < oud)

/-- Art. 2:334e: wat deze houder voor dit belang bij deze verkrijger krijgt. `bekend`: wat er verder bekend is van de houders. Lid 1: hij wordt "lid of aandeelhouder van alle verkrijgende rechtspersonen", behalve in de gevallen van lid 2 en 3. Bij een stichting valt er niets te krijgen: zij heeft geen leden (art. 2:285 lid 1). -/
@[artikel "2:334e" 1, artikel "2:334e" 2, artikel "2:334e" 3]
def Splitsing.wordtHouder (s : Splitsing) (bekend : List Splitsingsbelang) (b : Splitsingsbelang) (v : Splitsingsverkrijger) : Fusieopvolging :=
  let u := b.uitkomst
  if s.splitser.zekerGeenHouder b.houder then .geenBelang
  else if v.vorm == .stichting || v.nieuweDochter || s.eigenAandeel b v || u.schadeloos334ee1 || u.uitgetreden334qq.contains v.nummer || s.teWeinigVoorEen bekend b v then .niets
  else if titel7NvOfBv v.vorm && s.soort == some .zuiver && u.alleenBij334cc.any (!·.contains v.nummer) then .niets
  else match v.toekenning with
    | .doorGroepsmaatschappij g => .lidOfAandeelhouderVan g.nummer
    | .aanHouders | .alleAanSplitser _ _ | .deelsAanSplitser _ _ | .geen => .lidOfAandeelhouderVan v.nummer

/-- Art. 2:334e lid 1: van welke rechtspersonen hij door de splitsing lid of aandeelhouder wordt. -/
@[artikel "2:334e" 1]
def Splitsing.nieuweBelangen (s : Splitsing) (bekend : List Splitsingsbelang) (b : Splitsingsbelang) : List Nat := s.verkrijgers.filterMap fun v => match s.wordtHouder bekend b v with
  | .lidOfAandeelhouderVan n => some n
  | .behoudt | .niets | .geenBelang => none

/-- Wat de houders van de splitsende rechtspersoon hebben. Wie houder is, zegt `Fusiepartij.houders`; `bekend` zegt daarvan alleen hoe en hoeveel. Zijn de houders niet bekend, dan geldt wat is opgegeven. -/
@[artikel "2:334e" 1]
def Splitsing.belangen (s : Splitsing) (bekend : List Splitsingsbelang) : List Splitsingsbelang :=
  if s.splitser.houders.isEmpty then bekend else s.splitser.houders.flatMap fun h =>
    let b := bekend.filter (·.houder == h)
    if b.isEmpty then [splitsingBelang h] else b

/-- Art. 2:334e lid 1 met 2:334f lid 2 onder j: door deze verkrijger wordt iemand lid of aandeelhouder. Zijn de houders van de splitsende rechtspersoon niet bekend, dan is er altijd wel iemand, ook als
een bekende houder niets krijgt, tenzij de verkrijger een stichting of een nieuwe dochter is. -/
@[artikel "2:334e" 1, artikel "2:334f" 2]
def Splitsing.belangGaatOver (s : Splitsing) (bekend : List Splitsingsbelang) (v : Splitsingsverkrijger) : Bool :=
  s.splitser.vorm != .stichting && if s.splitser.houders.isEmpty then v.vorm != .stichting && !v.nieuweDochter
    else (s.belangen bekend).any (s.wordtHouder (s.belangen bekend) · v != .niets)

/-- Art. 2:334c lid 1, 2:334e lid 3 onder a en 2:334ii lid 1: deze toekenning is mogelijk. De splitsende rechtspersoon kan alleen aandelen krijgen in een nv of bv, en alleen als hij zelf blijft bestaan; een groepsmaatschappij geeft alleen aandelen als een vennootschap zich splitst en een
vennootschap verkrijgt, en alleen als zij zelf een vennootschap is en een ander dan de splitsende: die is zelf al partij. -/
@[artikel "2:334c" 1, artikel "2:334e" 3, artikel "2:334ii" 1]
def Splitsing.toekenningKan (s : Splitsing) (v : Splitsingsverkrijger) : Bool := match v.toekenning with
  | .alleAanSplitser _ _ | .deelsAanSplitser _ _ => titel7NvOfBv v.vorm && !s.houdtOp
  | .doorGroepsmaatschappij g => titel7NvOfBv v.vorm && titel7NvOfBv s.splitser.vorm && g.vennootschap && g.nummer != s.splitser.nummer && g.nummer != v.nummer
  | .aanHouders | .geen => true

/-- Art. 2:334e lid 1: de akte geeft wie daar recht op heeft ook echt een lidmaatschap of aandelen: bij elke verkrijger waar iemand iets krijgt, staat een toekenning aan de leden of aandeelhouders, en zij is mogelijk. -/
@[artikel "2:334e" 1]
def Splitsing.toekenningKlopt (s : Splitsing) (bekend : List Splitsingsbelang) : Bool := s.verkrijgers.all fun v => s.toekenningKan v && v.kentToeAanHouders == s.belangGaatOver bekend v

/-- Art. 2:308 en 2:334a–2:334e: deze splitsing mag: titel 7 geldt voor elke partij, het is een zuivere splitsing of afsplitsing, de vormen passen, niemands toestand staat in de weg, geen deel is minder dan nul waard waar dat niet mag, en de leden of aandeelhouders krijgen wat hun toekomt. -/
@[artikel "2:308" 1, artikel "2:308" 2, artikel "2:334a" 1, artikel "2:334b" 1, artikel "2:334d", artikel "2:334e" 1]
def Splitsing.toegestaan (s : Splitsing) (bekend : List Splitsingsbelang) : Bool :=
  s.deelnemers.all (fun p => art2_308_geldt p.vorm p.organisatie p.vanAppartementseigenaars) && s.soort.isSome && s.verkrijgers.all s.vormPast && s.toestandMag && s.waardenMogen && s.toekenningKlopt bekend

/-- **Splitst een bv zich in tweeën, dan wordt haar aandeelhouder aandeelhouder van allebei.** Wordt het een eigen dochter van de bv, dan krijgt hij niets: hij houdt zijn aandelen in de bv. Wie geen aandeelhouder is, krijgt niets. Heeft hij bij één nieuw voor drie oude maar twee aandelen, dan krijgt hij bij
die bv niets, en bij de andere wel. -/
theorem art2_334e_lid1_allebei : let z := splitsingZuiver; let b := splitsingBelang 9; let k (n : Nat) : Splitsingsbelang := { b with aandelen := some n, ruil := [(2, (1, 3))] }
    z.nieuweBelangen [] b = [2, 3] ∧ splitsingUitzakking.nieuweBelangen [] b = [] ∧ z.nieuweBelangen [] (splitsingBelang 7) = [] ∧ z.nieuweBelangen [] (k 3) = [2, 3] ∧ z.nieuweBelangen [] (k 2) = [3] ∧
    z.wordtHouder [] (splitsingBelang 7) (splitsingNieuw 2 .beslotenVennootschap .aanHouders) = .geenBelang ∧
    z.nieuweBelangen [] { b with uitkomst := { splitsingGewoneUitkomst with schadeloos334ee1 := true } } = [] ∧ z.nieuweBelangen [] { b with uitkomst := { splitsingGewoneUitkomst with uitgetreden334qq := [3] } } = [2] ∧
    z.nieuweBelangen [] { b with uitkomst := { splitsingGewoneUitkomst with uitgetreden334qq := [2, 3] } } = [] := by decide

/-- **Vier aandelen zijn er vier, ook als er twee van zijn verpand.** Bij één nieuw voor drie oude geven twee aandelen niets, maar twee en twee samen wel één. Houdt hij er twee voor rekening van de splitsende bv, dan tellen die niet mee, en evenmin die waarvoor hij al is schadeloosgesteld. Aandelen van een ander
of met een andere ruilverhouding tellen ook niet mee. -/
theorem art2_334e_lid3_c_samen : let z := splitsingZuiver; let v := splitsingNieuw 2 .beslotenVennootschap .aanHouders; let vrij : Splitsingsbelang := { splitsingBelang 9 with aandelen := some 2, ruil := [(2, (1, 3))] }
    let met (x : Splitsingsbelang) := z.wordtHouder [vrij, x] vrij v
    z.wordtHouder [vrij] vrij v = .niets ∧ met vrij = .lidOfAandeelhouderVan 2 ∧ met { vrij with aandelen := some 1 } = .lidOfAandeelhouderVan 2 ∧ met { vrij with aandelen := some 0 } = .niets ∧ met { vrij with aandelen := none } = .lidOfAandeelhouderVan 2 ∧
    met { vrij with houder := 8 } = .niets ∧ met { vrij with houding := .voorRekeningVan 1 true } = .niets ∧ met { vrij with ruil := [(2, (1, 4))] } = .niets ∧ met { vrij with uitkomst := { splitsingGewoneUitkomst with schadeloos334ee1 := true } } = .niets ∧
    met { vrij with uitkomst := { splitsingGewoneUitkomst with uitgetreden334qq := [2] } } = .niets ∧ met { vrij with uitkomst := { splitsingGewoneUitkomst with uitgetreden334qq := [3] } } = .lidOfAandeelhouderVan 2 ∧
    z.belangGaatOver [vrij] v = false ∧ z.belangGaatOver [vrij, vrij] v = true := by decide

/-- **Geeft de moeder van de verkrijger de aandelen, dan wordt de aandeelhouder daar aandeelhouder en niet bij de verkrijger** (art. 2:334ii lid 1). Ook dan klopt de akte, en ook als er maar één bestaande verkrijger is. Zegt de akte dat niemand iets krijgt, dan klopt zij niet. Bij verenigingen bestaat deze weg niet. Zij is ook partij: zij moet een vennootschap zijn,
niet failliet, en een ander dan de bv die zich splitst en de verkrijger zelf. -/
theorem art2_334e_lid3_b_groepsmaatschappij : let bv := Rechtsvorm.beslotenVennootschap; let door (n : Nat) (v : Rechtsvorm) (t : Titel7Toestand) := Splitsingstoekenning.doorGroepsmaatschappij { fusiePartij n v [4] with toestand := t }; let groep := door 5 bv {}; let z := splitsingZuiver; let s (v : Rechtsvorm) (t : Splitsingstoekenning) : Splitsing := { z with splitser := fusiePartij 1 v [9], verkrijgers := [splitsingBestaand 2 v [8] t, splitsingNieuw 3 v .aanHouders] }
    let een (t : Splitsingstoekenning) : Splitsing := { z with verkrijgers := [splitsingBestaand 2 bv [5] t], beschrijving := [splitsingPand (some 2), splitsingVoorraad (some 1)] }
    (s bv groep).nieuweBelangen [] (splitsingBelang 9) = [5, 3] ∧ (s bv groep).toegestaan [] = true ∧ (s bv .geen).toegestaan [] = false ∧ (een groep).toegestaan [] = true ∧ (een .geen).toegestaan [] = false ∧
    (s .vereniging groep).toegestaan [] = false ∧ (s .vereniging .aanHouders).toegestaan [] = true ∧
    (s bv groep).partijen.map (·.nummer) = [1, 2] ∧ (s bv groep).deelnemers.map (·.nummer) = [1, 2, 5] ∧ (s bv (door 2 bv {})).deelnemers.map (·.nummer) = [1, 2] ∧ (s bv (door 2 bv {})).toegestaan [] = false ∧ (een (door 1 bv {})).toegestaan [] = false ∧
    (s bv (door 5 .vereniging {})).toegestaan [] = false ∧ (s bv (door 5 .naamlozeVennootschap {})).toegestaan [] = true ∧ (s bv (door 5 bv { insolventie := .surseance })).toegestaan [] = false := by decide +kernel

/-- **Van een beurs-nv zijn niet alle aandeelhouders bekend, en die krijgen ook aandelen.** Dat één bekende aandeelhouder te weinig aandelen heeft voor de ruil, maakt de toekenning aan de anderen niet fout. Is hij de enige aandeelhouder, dan wel. -/
theorem art2_334e_lid1_onbekendeHouders : let nv := Rechtsvorm.naamlozeVennootschap; let s (houders : List Nat) (t : Splitsingstoekenning) : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 nv houders, verkrijgers := [splitsingNieuw 2 nv t, splitsingNieuw 3 nv .aanHouders] }
    let klein : Splitsingsbelang := { splitsingBelang 9 with aandelen := some 1, ruil := [(2, (1, 3))] }
    (s [] .aanHouders).toegestaan [klein] = true ∧ (s [] .geen).toegestaan [klein] = false ∧ (s [9] .aanHouders).toegestaan [klein] = false ∧ (s [9] .geen).toegestaan [klein] = true := by decide

/-- **Een bv die verdwijnt, kan geen aandelen houden.** Krijgt zij bij een zuivere splitsing een deel van de aandelen in een nieuwe bv, dan mag dat niet; houdt zij de lening zelf en blijft zij dus bestaan, dan mag het wel, als haar aandeelhouder de rest krijgt. In een vereniging kan zij nooit aandelen hebben, en in een stichting ook niet. -/
theorem art2_334e_lid1_deelsAanSplitser : let bv := Rechtsvorm.beslotenVennootschap; let deels := Splitsingstoekenning.deelsAanSplitser 50 45; let s (a v : Rechtsvorm) (t : Splitsingstoekenning) (lening : Nat) : Splitsing := { splitser := fusiePartij 1 a [9], verkrijgers := [splitsingNieuw 2 v t, splitsingNieuw 3 v .aanHouders], beschrijving := [splitsingPand (some 2), splitsingVoorraad (some 3), splitsingLening (some lening)] }
    let st (t : Splitsingstoekenning) : Splitsing := { splitser := fusiePartij 1 .stichting [], verkrijgers := [splitsingNieuw 2 .stichting t], beschrijving := [splitsingPand (some 2), splitsingVoorraad (some 1)] }
    (s bv bv deels 2).toegestaan [] = false ∧ (s bv bv .aanHouders 2).toegestaan [] = true ∧ (s bv bv deels 1).toegestaan [] = true ∧ (s .vereniging .vereniging deels 1).toekenningKlopt [] = false ∧ (s .vereniging .vereniging .aanHouders 1).toekenningKlopt [] = true ∧
    (st (.alleAanSplitser 50 45)).toegestaan [] = false ∧ (st .geen).toegestaan [] = true := by decide

/-- **Wie twee broers met ruzie uit elkaar wil halen, kan elk een eigen bv geven** (art. 2:334cc). Dat kan alleen bij een zuivere splitsing: blijft de oude bv bestaan, dan worden zij allebei aandeelhouder van elke verkrijger. Bij verenigingen kan het ook niet. -/
theorem art2_334e_lid3_b_ruziesplitsing : let bv := Rechtsvorm.beslotenVennootschap; let u (ns : List Nat) (h : Nat) : Splitsingsbelang := { splitsingBelang h with uitkomst := { splitsingGewoneUitkomst with alleenBij334cc := some ns } }
    let s (v : Rechtsvorm) (rest : List Splitsingsbestanddeel) : Splitsing := { splitser := fusiePartij 1 v [8, 9], verkrijgers := [splitsingNieuw 2 v .aanHouders, splitsingNieuw 3 v .aanHouders], beschrijving := [splitsingPand (some 2), splitsingVoorraad (some 3)] ++ rest }
    (s bv []).nieuweBelangen [] (u [2] 8) = [2] ∧ (s bv []).nieuweBelangen [] (u [3] 9) = [3] ∧ (s bv [splitsingLening (some 1)]).nieuweBelangen [] (u [2] 8) = [2, 3] ∧ (s .vereniging []).nieuweBelangen [] (u [2] 8) = [2, 3] := by decide

/-- **Heeft bv 2 zelf aandelen in bv 1, en krijgt zij bij de splitsing een deel van bv 1, dan krijgt zij daarvoor geen aandelen in zichzelf, maar wel in bv 3.** Bij een fusie zouden haar aandelen helemaal vervallen (art. 2:325 lid 4). Aandelen die bv 1 in zichzelf houdt, leveren bij geen van beide iets
op, ook niet als een ander ze voor haar houdt. Een lidmaatschap is geen aandeel. -/
theorem art2_334e_lid2_eigenAandelen (t : Bool) : let bv := Rechtsvorm.beslotenVennootschap; let s (v : Rechtsvorm) : Splitsing := { splitser := fusiePartij 1 v [1, 2, 7, 9], verkrijgers := [splitsingBestaand 2 v [8] .aanHouders, splitsingNieuw 3 v .aanHouders], beschrijving := [splitsingPand (some 2), splitsingVoorraad (some 3)] }
    let na (v : Rechtsvorm) (h : Nat) (a : Aandeelhouding) := (s v).nieuweBelangen [] { splitsingBelang h with houding := a }
    na bv 2 .eigenRekening = [3] ∧ na bv 1 .eigenRekening = [] ∧ na bv 9 .eigenRekening = [2, 3] ∧ na bv 7 (.voorRekeningVan 1 t) = [] ∧ na bv 7 (.voorRekeningVan 2 t) = [3] ∧ na .vereniging 2 .eigenRekening = [2, 3] ∧
    titel7AandeelVervalt [1, 2, 3] 2 .eigenRekening = true := by cases t <;> decide

/-- **De akte moet de aandeelhouders hun aandelen ook geven.** Zegt zij dat niemand iets krijgt, of houdt de bv de helft van een nieuwe bv zelf terwijl zij al haar eigen aandelen heeft en dus niemand de andere helft krijgt, dan klopt zij niet. Een stichting die zich splitst, heeft niemand om iets aan te geven. Een bedrijf afsplitsen naar de
moeder, de enige aandeelhouder, is geen afsplitsing: zij kent niemand aandelen toe. -/
theorem art2_334a_334e_toegestaan : let bv := Rechtsvorm.beslotenVennootschap; let z := splitsingZuiver; let m (a : Rechtsvorm) (houders : List Nat) (vs : List Splitsingsverkrijger) (bs : List Splitsingsbestanddeel) := ({ splitser := fusiePartij 1 a houders, verkrijgers := vs, beschrijving := bs } : Splitsing).toegestaan []
    let twee := [splitsingPand (some 2), splitsingVoorraad (some 3)]; let deel := [splitsingPand (some 2), splitsingVoorraad (some 1)]; let st := fun n => splitsingNieuw n .stichting .geen
    z.toegestaan [] = true ∧ splitsingUitzakking.toegestaan [] = true ∧ m bv [9] [splitsingNieuw 2 bv .geen, splitsingNieuw 3 bv .aanHouders] twee = false ∧ m .stichting [] [st 2, st 3] twee = true ∧ m .stichting [] [splitsingNieuw 2 .stichting .aanHouders, st 3] twee = false ∧
    m .stichting [] [splitsingNieuw 2 bv (.alleAanSplitser 100 90)] deel = true ∧ m bv [2] [splitsingBestaand 2 bv [8] .geen] deel = false ∧ m bv [2] [splitsingBestaand 2 bv [8] .geen, splitsingNieuw 3 bv .aanHouders] twee = true ∧
    m .naamlozeVennootschap [] z.verkrijgers twee = true ∧ m .naamlozeVennootschap [] [splitsingNieuw 2 bv (.alleAanSplitser 100 90)] deel = true ∧ m .naamlozeVennootschap [] [splitsingNieuw 2 bv .geen, splitsingNieuw 3 bv .aanHouders] twee = false ∧ m .vereniging [8, 9] [splitsingNieuw 2 .vereniging .aanHouders, splitsingNieuw 3 .vereniging .aanHouders] twee = true ∧
    m bv [9] [splitsingNieuw 2 .stichting .geen, splitsingNieuw 3 bv .aanHouders] twee = false ∧ ({ z with splitser := { z.splitser with vorm := .vereniging, vanAppartementseigenaars := true }, verkrijgers := [splitsingNieuw 2 .vereniging .aanHouders, splitsingNieuw 3 .vereniging .aanHouders] } : Splitsing).toegestaan [] = false ∧
    (let half := [splitsingNieuw 2 bv (.deelsAanSplitser 50 45)]; m bv [9] half deel = true ∧ m bv [1] half deel = false) ∧
    ({ z with splitser := { z.splitser with toestand := { insolventie := .surseance } } } : Splitsing).toegestaan [] = false ∧ m .stichting [] [st 2, st 3] (splitsingLening (some 3) :: twee) = false := by decide

/-! ## Het voorstel (art. 2:334f) -/

/-- Wat een voorstel tot splitsing vermeldt. Rechtspersonen zijn nummers. -/
@[artikel "2:334f" 2, artikel "2:334f" 4]
inductive Splitsingsvermelding where
  /-- a: "de rechtsvorm, naam en zetel", van de partijen en van wie wordt opgericht. -/
  | rechtsvormNaamEnZetel (rechtspersoon : Nat)
  /-- b: de statuten "zoals die … luiden en zoals zij na de splitsing zullen luiden", en voor wie wordt opgericht "het ontwerp van de akte van oprichting". -/
  | statutenNu (rechtspersoon : Nat) | statutenNaSplitsing (rechtspersoon : Nat) | ontwerpOprichtingsakte (rechtspersoon : Nat)
  /-- c: "of het gehele vermogen … zal overgaan of een gedeelte daarvan". -/
  | geheel (alles : Bool)
  /-- d: waar dit vermogensbestanddeel heen gaat, of dat het wordt behouden. -/
  | bestanddeel (naam : String) (naar : Nat)
  /-- d: "een pro forma winst- en verliesrekening dan wel exploitatierekening". -/
  | proFormaRekening (rechtspersoon : Nat)
  /-- e: de waarde van het deel dat deze rechtspersoon krijgt of houdt, op de dag van de laatste cijfers. -/
  | waardeDeel (rechtspersoon : Nat) (per : Option Dag) (waarde : Int)
  /-- e: de waarde van de aandelen die de splitsende rechtspersoon krijgt. -/
  | waardeAandelen (per : Option Dag) (waarde : Nat)
  /-- f: rechten of vergoedingen (art. 2:334p) voor wie bijzondere rechten heeft, "en met ingang van welk tijdstip". -/
  | rechtenBijzonderGerechtigden | ingangRechten
  /-- g: voordelen voor een bestuurder, commissaris of andere betrokkene. -/
  | voordelen
  /-- h: de samenstelling van het bestuur en van de raad van commissarissen na de splitsing. -/
  | bestuurNaSplitsing (rechtspersoon : Nat) | raadNaSplitsing (rechtspersoon : Nat)
  /-- i: vanaf wanneer deze verkrijger de cijfers van zijn deel verantwoordt. -/
  | cijfersVanaf (verkrijger : Nat) (dag : Dag)
  /-- j: maatregelen bij het verkrijgen van lidmaatschap of aandeelhouderschap. -/
  | maatregelenLidmaatschap
  /-- k: voortzetting of beëindiging van werkzaamheden. -/
  | werkzaamheden
  /-- l: wie "in voorkomend geval" het besluit moet goedkeuren. -/
  | goedkeurders
  /-- Lid 4: de invloed op de goodwill en de uitkeerbare reserves. -/
  | goodwill (rechtspersoon : Nat) | uitkeerbareReserves (rechtspersoon : Nat)
  deriving DecidableEq, Repr

/-- Hoe de waarden in het voorstel zijn berekend: "met inachtneming van de derde zin" van art. 2:334g lid 2. -/
@[artikel "2:334f" 2, artikel "2:334g" 2]
structure Splitsingswaardering where
  /-- "de indeling en de waarderingsmethoden die in de laatst vastgestelde jaarrekening … zijn toegepast". -/
  zelfdeIndeling : Bool
  zelfdeWaardering : Bool
  /-- Er wordt "gemotiveerd" van afgeweken. -/
  gemotiveerd : Bool
  /-- "de actuele waarde belangrijk afwijkt van de boekwaarde". -/
  actueleWaardeWijktBelangrijkAf : Bool
  deriving DecidableEq, Repr

/-- Art. 2:334f lid 2 onder e met 2:334g lid 2, derde zin: dezelfde indeling en waarderingsmethoden als in de laatste jaarrekening, "tenzij daarvan gemotiveerd wordt afgeweken op grond dat de actuele waarde belangrijk afwijkt van de boekwaarde". -/
@[artikel "2:334f" 2, artikel "2:334g" 2]
def Splitsingswaardering.inOrde (w : Splitsingswaardering) : Bool := (w.zelfdeIndeling && w.zelfdeWaardering) || (w.gemotiveerd && w.actueleWaardeWijktBelangrijkAf)

/-- Voor voorbeelden: zoals in de laatste jaarrekening. -/
def splitsingGewoneWaardering : Splitsingswaardering := ⟨true, true, false, false⟩

/-- **Het voorstel rekent met dezelfde methoden als een tussentijdse opstelling.** Voor een opstelling van een goede dag met de juiste reserves geldt precies dezelfde eis (`Titel7Tussenstand.inOrde`). Andere methoden mogen alleen met uitleg, en alleen als de actuele waarde belangrijk afwijkt. -/
theorem art2_334f_lid2_e_methoden (t : Titel7Tussenstand) (hj : t.jaarrekening = false) (hv : titel7VroegsteStand t.neergelegd ≤ t.standPer) (hn : t.standPer ≤ t.neergelegd) (hw : t.opgenomenWet = t.teReserverenWet) (hs : t.opgenomenStatuten = t.teReserverenStatuten) :
    t.inOrde = (Splitsingswaardering.mk t.zelfdeIndeling t.zelfdeWaardering t.gemotiveerd t.actueleWaardeWijktBelangrijkAf).inOrde ∧ splitsingGewoneWaardering.inOrde = true ∧ (Splitsingswaardering.mk false true false true).inOrde = false ∧
    (Splitsingswaardering.mk true false true false).inOrde = false ∧ (Splitsingswaardering.mk false false true true).inOrde = true := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  simp [Titel7Tussenstand.inOrde, Splitsingswaardering.inOrde, hj, hv, hn, hw, hs]

/-- Feiten die bepalen wat het voorstel moet vermelden en niet uit de splitsing zelf blijken. -/
@[artikel "2:334f" 2]
structure Splitsingsfeiten where
  voordeelToegekend : Bool
  /-- De rechtspersonen die na de splitsing een raad van commissarissen zullen hebben. -/
  raadNa : List Nat
  /-- Iemand moet het besluit van een van de partijen goedkeuren. -/
  goedkeuringNodig : Bool
  belangen : List Splitsingsbelang
  /-- De dag waarop de jaarrekening of tussentijdse vermogensopstelling van de splitsende rechtspersoon betrekking heeft. `none`: die is er niet, en dan is er geen goed voorstel. -/
  waardePer : Option Dag
  waardering : Splitsingswaardering
  deriving DecidableEq, Repr

/-- Voor voorbeelden: niets bijzonders, met cijfers per eind 2025. -/
def splitsingKaleFeiten : Splitsingsfeiten := { voordeelToegekend := false, raadNa := [], goedkeuringNodig := false, belangen := [], waardePer := some (Datum.nr ⟨2025, 12, 31⟩), waardering := splitsingGewoneWaardering }

/-- Art. 2:334f lid 2 en lid 4, tweede zin: wat het voorstel in dit geval ten minste vermeldt. De waarde van wat de splitsende rechtspersoon behoudt, hoeft er in faillissement niet in (art. 2:334b lid 7). Goodwill en reserves niet als alle partijen verenigingen of stichtingen zijn. Kent een groepsmaatschappij de aandelen toe,
dan staan haar statuten erin en niet die van de verkrijger (lid 2 onder b geldt dan niet voor hem). -/
@[artikel "2:334f" 2, artikel "2:334f" 4, artikel "2:334b" 7, artikel "2:334ii" 3]
def Splitsing.vermeldingen (s : Splitsing) (f : Splitsingsfeiten) : List Splitsingsvermelding :=
  let als (b : Bool) (ms : List Splitsingsvermelding) := if b then ms else []
  let zelf := s.splitser.nummer; let groepen := s.groepen.map (·.nummer); let na := s.overgebleven ++ groepen
  s.deelnemers.map (.rechtsvormNaamEnZetel ·.nummer) ++ (s.verkrijgers.filter (·.opgericht)).map (.rechtsvormNaamEnZetel ·.nummer) ++
    s.verkrijgers.flatMap (fun v => if v.groep.isSome then [] else if v.opgericht then [.ontwerpOprichtingsakte v.nummer] else [.statutenNu v.nummer, .statutenNaSplitsing v.nummer]) ++ (groepen ++ if s.houdtOp then [] else [zelf]).flatMap (fun n => [.statutenNu n, .statutenNaSplitsing n]) ++
    [.geheel s.allesGaatOver] ++ s.beschrijving.filterMap (fun b => b.naar.map (.bestanddeel b.naam)) ++ na.map .proFormaRekening ++
    s.verkrijgers.map (fun v => .waardeDeel v.nummer f.waardePer (s.waardeVan v.nummer true)) ++ als (!s.houdtOp && !s.inFaillissement) [.waardeDeel zelf f.waardePer (s.waardeVan zelf true)] ++
    als (!s.houdtOp && s.verkrijgers.any fun v => 0 < v.waardeVoorSplitser true || v.alleAandelenNaarSplitser) [.waardeAandelen f.waardePer (s.waardeAandelen true)] ++
    als (!s.splitser.bijzonderGerechtigden.isEmpty) [.rechtenBijzonderGerechtigden, .ingangRechten] ++ als f.voordeelToegekend [.voordelen] ++ na.map .bestuurNaSplitsing ++ (na.filter f.raadNa.contains).map .raadNaSplitsing ++
    s.verkrijgers.map (fun v => .cijfersVanaf v.nummer v.cijfersVanaf) ++ als (s.verkrijgers.any (s.belangGaatOver f.belangen)) [.maatregelenLidmaatschap] ++ [.werkzaamheden] ++ als f.goedkeuringNodig [.goedkeurders] ++
    als (!s.deelnemers.all fun p => [Rechtsvorm.vereniging, .stichting].contains p.vorm) (na.map .goodwill ++ na.map .uitkeerbareReserves)

attribute [artikel "2:334f" 3] Titel7Handtekening Titel7Handtekening.inOrde
attribute [artikel "2:334f" 3, artikel "2:334f" 4] titel7VoorstelGetekend

/-- Art. 2:334f: het voorstel is volledig, met waarden die naar de goede dag en met de goede methoden zijn berekend, door "De besturen van de partijen" opgesteld, en getekend (`titel7VoorstelGetekend`). `os`: de ondertekening per partij, met haar nummer. Wordt een partij vergeten, dan is het voorstel niet goed. Wie wordt opgericht, tekent niet: hij is geen partij. -/
@[artikel "2:334f" 1, artikel "2:334f" 2, artikel "2:334f" 3, artikel "2:334f" 4]
def Splitsing.voorstelInOrde (s : Splitsing) (f : Splitsingsfeiten) (opgesteldDoor : List Nat) (inVoorstel : List Splitsingsvermelding) (os : List (Nat × Titel7Ondertekening)) : Bool :=
  f.waardePer.isSome && f.waardering.inOrde && s.deelnemers.all (fun p => opgesteldDoor.contains p.nummer && (os.lookup p.nummer).isSome) && (s.vermeldingen f).all inVoorstel.contains &&
    titel7VoorstelGetekend (s.deelnemers.map (·.vorm)) (s.deelnemers.filterMap fun p => os.lookup p.nummer)

/-- **Wat er in het voorstel moet staan, bij een splitsing in tweeën en bij een nieuwe dochter.** De waarde is die van de laatste cijfers. De dochter maakt dat ook de oude bv iets vermeldt: haar statuten, wat zij houdt en wat haar aandelen waard zijn. Dan gaan er geen aandelen naar de aandeelhouders, en hoeven er
geen maatregelen te worden vermeld. -/
theorem art2_334f_lid2_vermeldingen : let k := splitsingKaleFeiten; let per := k.waardePer; let d := Datum.nr ⟨2026, 1, 1⟩
    splitsingZuiver.vermeldingen k = [.rechtsvormNaamEnZetel 1, .rechtsvormNaamEnZetel 2, .rechtsvormNaamEnZetel 3, .ontwerpOprichtingsakte 2, .ontwerpOprichtingsakte 3, .geheel true, .bestanddeel "pand" 2, .bestanddeel "lening" 2, .bestanddeel "voorraad" 3, .proFormaRekening 2, .proFormaRekening 3,
      .waardeDeel 2 per 10, .waardeDeel 3 per 60, .bestuurNaSplitsing 2, .bestuurNaSplitsing 3, .cijfersVanaf 2 d, .cijfersVanaf 3 d, .maatregelenLidmaatschap, .werkzaamheden, .goodwill 2, .goodwill 3, .uitkeerbareReserves 2, .uitkeerbareReserves 3] ∧
    splitsingUitzakking.vermeldingen k = [.rechtsvormNaamEnZetel 1, .rechtsvormNaamEnZetel 2, .ontwerpOprichtingsakte 2, .statutenNu 1, .statutenNaSplitsing 1, .geheel false, .bestanddeel "pand" 2, .bestanddeel "lening" 2, .bestanddeel "voorraad" 1, .proFormaRekening 2, .proFormaRekening 1,
      .waardeDeel 2 per 10, .waardeDeel 1 per 60, .waardeAandelen per 10, .bestuurNaSplitsing 2, .bestuurNaSplitsing 1, .cijfersVanaf 2 d, .werkzaamheden, .goodwill 2, .goodwill 1, .uitkeerbareReserves 2, .uitkeerbareReserves 1] := by decide

/-- **Bijzondere feiten geven bijzondere vermeldingen.** Een winstrecht, een voordeel voor een bestuurder, een raad van commissarissen of een goedkeurder hoort erin. Twee verenigingen zeggen niets over goodwill, een coöperatie wel. Een bestaande verkrijger laat zijn statuten zien. In faillissement hoeft de waarde van wat de
bv houdt er niet in, in surseance wel. Waar een vergeten machine heen gaat, kan niemand vermelden. -/
theorem art2_334f_lid2_4_bijzonder : let k := splitsingKaleFeiten; let z := splitsingZuiver; let u := splitsingUitzakking; let zegt (s : Splitsing) (f : Splitsingsfeiten) (m : Splitsingsvermelding) := (s.vermeldingen f).contains m; let recht := { z with splitser := { z.splitser with bijzonderGerechtigden := [5] } }
    let v (a : Rechtsvorm) : Splitsing := { z with splitser := fusiePartij 1 a [9], verkrijgers := [splitsingNieuw 2 a .aanHouders, splitsingNieuw 3 a .aanHouders] }; let t (i : Titel7Insolventie) : Splitsing := { u with splitser := { u.splitser with toestand := { insolventie := i } } }
    let o := { z with verkrijgers := [splitsingBestaand 2 .beslotenVennootschap [8] .aanHouders, splitsingNieuw 3 .beslotenVennootschap .aanHouders] }
    zegt recht k .rechtenBijzonderGerechtigden = true ∧ zegt recht k .ingangRechten = true ∧ zegt z k .ingangRechten = false ∧ zegt z { k with voordeelToegekend := true } .voordelen = true ∧ zegt z k .voordelen = false ∧
    zegt z { k with raadNa := [3] } (.raadNaSplitsing 3) = true ∧ zegt z { k with raadNa := [3] } (.raadNaSplitsing 2) = false ∧ zegt z { k with goedkeuringNodig := true } .goedkeurders = true ∧ zegt z k .goedkeurders = false ∧
    zegt (v .vereniging) k (.goodwill 2) = false ∧ zegt (v .vereniging) k (.uitkeerbareReserves 2) = false ∧ zegt (v .stichting) k (.goodwill 2) = false ∧ zegt (v .cooperatie) k (.goodwill 2) = true ∧
    zegt o k (.statutenNu 2) = true ∧ zegt o k (.statutenNaSplitsing 2) = true ∧ zegt o k (.ontwerpOprichtingsakte 2) = false ∧
    zegt (t .faillissement) k (.waardeDeel 1 k.waardePer 60) = false ∧ zegt (t .surseance) k (.waardeDeel 1 k.waardePer 60) = true ∧ zegt (t .faillissement) k (.waardeAandelen k.waardePer 10) = true ∧
    ({ z with beschrijving := splitsingPand none :: z.beschrijving } : Splitsing).vermeldingen k = z.vermeldingen k := by decide

/-- **Vergeet het voorstel één vereist punt, dan is het niet goed.** Ook een verkeerde waarde, een waarde zonder dag, andere methoden zonder goede reden, een bestuur dat niet meedeed of een bestuurder die zonder uitleg niet tekent, is een fout. De raad van commissarissen moet het goedkeuren. Een bestaande verkrijger is partij en moet ook tekenen; een nieuwe niet. -/
theorem art2_334f_voorstel : let z := splitsingZuiver; let k := splitsingKaleFeiten; let alle := z.vermeldingen k; let t : Titel7Ondertekening := ⟨[4], [(4, .gezet)], none⟩
    let o := { z with verkrijgers := [splitsingBestaand 2 .beslotenVennootschap [8] .aanHouders, splitsingNieuw 3 .beslotenVennootschap .aanHouders] }; let st : Splitsing := { z with splitser := fusiePartij 1 .stichting [], verkrijgers := [splitsingNieuw 2 .stichting .geen, splitsingNieuw 3 .stichting .geen] }
    z.voorstelInOrde k [1] alle [(1, t)] = true ∧ alle.all (fun m => !z.voorstelInOrde k [1] (alle.filter (· != m)) [(1, t)]) = true ∧ z.voorstelInOrde { k with waardePer := none } [1] alle [(1, t)] = false ∧ z.voorstelInOrde { k with waardePer := none } [1] (z.vermeldingen { k with waardePer := none }) [(1, t)] = false ∧ z.voorstelInOrde { k with waardering := ⟨true, false, true, false⟩ } [1] alle [(1, t)] = false ∧ z.voorstelInOrde k [] alle [(1, t)] = false ∧ z.voorstelInOrde k [1] alle [] = false ∧
    z.voorstelInOrde k [1] alle [(1, ⟨[4], [(4, .ontbreekt false)], none⟩)] = false ∧ z.voorstelInOrde k [1] alle [(1, ⟨[4], [(4, .ontbreekt true)], none⟩)] = true ∧ z.voorstelInOrde k [1] alle [(1, { t with raad := some (false, [4]) })] = false ∧
    st.voorstelInOrde k [1] (st.vermeldingen k) [(1, { t with raad := some (false, [4]) })] = true ∧
    o.voorstelInOrde k [1, 2] (o.vermeldingen k) [(1, t), (2, t)] = true ∧ o.voorstelInOrde k [1] (o.vermeldingen k) [(1, t), (2, t)] = false ∧ o.voorstelInOrde k [1, 2] (o.vermeldingen k) [(1, t)] = false := by decide

/-! ## De toelichting en verse cijfers (art. 2:334g) -/

attribute [artikel "2:334g" 1] Titel7Toelichtingsonderdeel titel7ToelichtingVolledig
attribute [artikel "2:334g" 2] titel7VroegsteStand Titel7Tussenstand Titel7Tussenstand.inOrde Titel7Cijfers.versInOrde
attribute [artikel "2:334g" 2, artikel "2:334g" 3] Titel7Boekjaarstand Titel7Boekjaarstand.tussentijdsNodig

/-- Art. 2:334g lid 1: het bestuur van deze partij gaf een volledige schriftelijke toelichting. Anders dan bij een fusie (art. 2:313 lid 3 en 4) kent deze afdeling geen uitzondering, ook niet als alle aandeelhouders ervan afzien. Art. 2:334hh lid 2 (afdeling 5) kent er wel een: `SplitsingVennootschapstraject.toelichtingenInOrde`. -/
@[artikel "2:334g" 1]
def splitsingToelichtingInOrde (toelichting : Nat → Fusietoelichting) (p : Fusiepartij) : Bool := titel7ToelichtingVolledig (toelichting p.nummer).schriftelijk (toelichting p.nummer).onderdelen

/-- Art. 2:334b lid 7, derde zin, met 2:334g lid 2: een failliete splitsende rechtspersoon hoeft geen verse cijfers te maken. Zijn ronde telt dan alsof er geen termijn voor loopt. `zonder334g`: art. 2:334g geldt voor deze splitsing
helemaal niet (art. 2:334hh lid 2), en dat is dan zo voor elke partij. -/
@[artikel "2:334b" 7, artikel "2:334g" 2, artikel "2:334hh" 2]
def Splitsing.metVrijstelling (s : Splitsing) (r : Titel7Ronde) (zonder334g : Bool := false) : Titel7Ronde :=
  if zonder334g || s.inFaillissement && r.cijfers.partij == s.splitser.nummer then { r with cijfers := { r.cijfers with stand := { r.cijfers.stand with eindeLaatsteVastgesteld := none } } } else r

/-- **Een curator hoeft geen nieuwe cijfers te maken, een bewindvoerder of gewoon bestuur wel.** De laatste cijfers zijn van eind 2025 en het voorstel is van 1 juli 2026. Voldoet de bv aan de halfjaarverslaggeving van een beursfonds (lid 3), dan hoeft het ook niet. -/
theorem art2_334g_lid2_curator : let d := Datum.nr ⟨2026, 7, 1⟩; let r (p : Nat) (h : Bool) : Titel7Ronde := { titel7Voorbeeldronde p d with cijfers := { partij := p, boekjaren := [], stand := ⟨some (Datum.nr ⟨2025, 12, 31⟩), d, h⟩, jaarrekeningMoetTerInzage := true } }
    let u := splitsingUitzakking; let nodig (i : Titel7Insolventie) (p : Nat) (h : Bool) := (({ u with splitser := { u.splitser with toestand := { insolventie := i } } } : Splitsing).metVrijstelling (r p h)).cijfers.stand.tussentijdsNodig
    nodig .faillissement 1 false = false ∧ nodig .surseance 1 false = true ∧ nodig .geen 1 false = true ∧ nodig .faillissement 2 false = true ∧ nodig .geen 1 true = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
