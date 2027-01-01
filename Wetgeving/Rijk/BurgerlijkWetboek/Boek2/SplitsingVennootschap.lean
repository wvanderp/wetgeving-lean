import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvVermogen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.FusieVennootschapBesluit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Splitsingsbesluit

/-!
# Burgerlijk Wetboek Boek 2, titel 7 afdeling 5: splitsing van nv en bv, van kapitaal tot inzage (art. 2:334v–2:334dd, 2:334hh en 2:334ii)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Deze regels komen naast die van afdeling 4 (`Splitsing.lean`, `SplitsingGevolgen.lean` en `Splitsingsbesluit.lean`). Het besluit, de schadeloosstelling en het hele traject (art. 2:334ee, 2:334ee1 en 2:334ff) staan in `SplitsingVennootschapBesluit.lean`. Art. 2:334gg is vervallen.
Bijna elk artikel heeft een tegenhanger bij fusie (`FusieVennootschap.lean`); wat daar `Titel7` of `titel7` heet, geldt hier ook.

Wie de aandelen heeft, staat op één plek: bij `Fusiepartij.houders`, met hoeveel en hoe in het `Concern`. Wat de houders krijgen, volgt daaruit met de ruilverhouding en de akte (`Splitsing.belangenUit`).

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:334w en 2:334aa lid 2: alleen een nv die blijft bestaan moet haar kapitaal dekken. Voor een bv vraagt deze afdeling niets. Andere lezing: een bv moet zich dan aan art. 2:216 houden, maar een splitsing is geen uitkering.
- Art. 2:334x, 2:334y onder a en b, 2:334z en 2:334aa lid 1 en 3: een ruilverhouding is er alleen als een vennootschap zich splitst en haar aandeelhouders ergens aandelen krijgen. Splitst een vereniging een deel af naar een andere vereniging en een deel naar een eigen nieuwe bv, dan valt er niets te ruilen. Andere lezing:
  de accountant moet dan toch een verklaring geven, over niets.
- Art. 2:334x lid 2 en 3 en 2:334bb: "toegekende aandelen" zijn wat er echt komt; waar schadeloosstelling voor is gevraagd (art. 2:334ee1), telt niet mee, zoals bij art. 2:325. Andere lezing: het bedrag uit het voorstel telt.
- Art. 2:334x lid 4: een groepsmaatschappij die aandelen toekent, is geen "verkrijgende rechtspersoon"; haar aandelen vervallen niet door dit lid. Andere lezing: wel, want zij geldt als partij; zo is art. 2:325 lid 4 gelezen, maar dat noemt "de fuserende vennootschappen".
- Art. 2:334y: wat zich niet voordoet, hoeft het voorstel niet te noemen, zoals bij art. 2:326. Andere lezing: het voorstel zegt dan dat het er niet is.
- Art. 2:334aa lid 2: bij elke partij die vennootschap is, legt haar accountant deze verklaring af, zoals bij art. 2:328 lid 1, tweede volzin. Andere lezing: alleen die van de nv die zich splitst.
- Art. 2:334bb lid 1: het gaat om nv's die aandelen toekennen, ook aan de splitsende rechtspersoon zelf, want art. 2:334hh lid 1 noemt dit artikel niet. De vrijstelling van art. 2:94a lid 6 en 2:94b lid 6 kan alleen als de splitsende rechtspersoon zelf alle aandelen neemt: hij is de enige die inbrengt.
  Andere lezing: ook als zijn aandeelhouders ze krijgen.
- Art. 2:334bb lid 1: de zes maanden van art. 2:94a lid 1 en 2:94b lid 1 tellen terug vanaf de dag waarop de splitsing van kracht wordt: dan is er een nieuwe nv, en dan zijn de aandelen genomen. Andere lezing: vanaf de dag van de akte.
- Art. 2:334bb met 2:204a en 2:204b: bij een bv vraagt deze afdeling geen beschrijving. Art. 2:334ii lid 3, laatste zin, noemt art. 2:204b wel; dat zegt dan alleen bij wie de inbreng telt (`Splitsing.inbrengBijBv`). Andere lezing: art. 2:204a en 2:204b gelden bij een splitsing uit zichzelf.
- Art. 2:334cc lid 1: de verdeling gaat per aandeelhouder, dus zij moeten bekend zijn, en iedereen moet ten minste in één verkrijger aandelen krijgen. Andere lezing: de akte kan ook per soort aandelen verdelen, zonder namen.
- Art. 2:334cc lid 1 onder c: de accountant moet "verklaren dat" de verdeling redelijk is; een afkeurend oordeel is niet genoeg. In art. 2:334aa lid 1 staat "verklaren of", en daar mag het wel.
- Art. 2:334hh lid 2: "evenredig" is precies: elk krijgt in elke nieuwe vennootschap hetzelfde deel van het nominale kapitaal als hij in de oude had (eigen aandelen van de oude niet meegeteld). Wie enig aandeelhouder is, krijgt altijd evenredig. Zijn de aandeelhouders niet bekend, dan moet er één soort aandelen zijn en voor elk oud aandeel
  een heel aantal nieuwe. Andere lezing: kleine afrondingen maken niet uit.
- Art. 2:334ii lid 2: "een andere groepsmaatschappij" is er één, en kapitaal "verschaft" wie aandelen voor eigen rekening heeft, zoals bij art. 2:333a lid 2. Andere lezing: meer dan een mag ook.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wanneer de afdeling geldt (art. 2:334v) -/

/-- Art. 2:334v: "indien bij een splitsing een naamloze of besloten vennootschap wordt gesplitst of wordt opgericht". -/
@[artikel "2:334v"]
def art2_334v_geldt (s : Splitsing) : Bool := s.splitser.vennootschap || s.verkrijgers.any fun v => v.opgericht && titel7NvOfBv v.vorm

/-- **Brengt een vereniging haar bedrijf onder in een nieuwe bv, dan geldt de afdeling ook.** Splitst zij zich in verenigingen, dan niet. Bij een fusie telt alleen of er een nv of bv meefuseert (art. 2:324). -/
theorem art2_334v_wanneer : let v := fusiePartij 1 .vereniging [7]; let u := splitsingUitzakking
    art2_334v_geldt splitsingZuiver = true ∧ art2_334v_geldt { u with splitser := v } = true ∧ art2_334v_geldt { u with splitser := v, verkrijgers := [splitsingNieuw 2 .vereniging .aanHouders] } = false ∧
    art2_334v_geldt { u with splitser := v, verkrijgers := [splitsingBestaand 2 .beslotenVennootschap [] .geen] } = false ∧ art2_334v_geldt { u with splitser := fusiePartij 1 .stichting [] } = true ∧
    art2_324_geldt { partijen := [v, fusiePartij 2 .vereniging [8]], verkrijger := .nieuw 3 .beslotenVennootschap } = false := by decide

/-- **Is de afdeling niet van toepassing, dan doet er geen enkele nv of bv mee**: bij een toegestane splitsing is dan noch de splitsende rechtspersoon, noch een verkrijger er een. -/
theorem art2_334v_anders (s : Splitsing) (bekend : List Splitsingsbelang) (h : s.toegestaan bekend = true) (hg : art2_334v_geldt s = false) : s.splitser.vennootschap = false ∧ ∀ v ∈ s.verkrijgers, titel7NvOfBv v.vorm = false := by
  refine ⟨by simp only [art2_334v_geldt, Bool.or_eq_false_iff] at hg; exact hg.1, fun v hv => ?_⟩
  simp only [art2_334v_geldt, Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true, not_and, Bool.not_eq_true] at hg
  have hp : s.vormPast v = true := by
    simp only [Splitsing.toegestaan, Bool.and_eq_true, List.all_eq_true] at h; exact h.1.1.1.2 v hv
  simp only [Splitsing.vormPast, Bool.or_eq_true, Bool.and_eq_true, Splitsingsverkrijger.nieuweDochter] at hp
  rcases hp with hp | ⟨_, ⟨ho, hn⟩, _⟩
  · have h1 := hg.1
    simp only [Fusiepartij.vennootschap] at h1
    revert hp h1
    cases s.splitser.vorm <;> cases v.vorm <;> decide
  · rw [hg.2 v hv ho] at hn; cases hn

/-! ## Wie de aandelen toekent (art. 2:334ii lid 1 en 3) -/

/-- Art. 2:334ii: wie bij deze verkrijger de aandelen toekent: hijzelf, of de groepsmaatschappij. Met de rechtsvorm. -/
@[artikel "2:334ii" 1, artikel "2:334ee1" 1]
def Splitsingsverkrijger.toekenner (v : Splitsingsverkrijger) : Nat × Rechtsvorm := (v.groep.map fun g => (g.nummer, g.vorm)).getD (v.nummer, v.vorm)

/-- Een bepaling met plichten voor een verkrijger: de letters na "334", het lid (0: geen leden) en het onderdeel. -/
@[artikel "2:334ii" 3]
structure SplitsingBepaling where
  artikel : String
  lid : Nat
  onder : String := ""
  deriving DecidableEq, Repr

/-- De artikelen 334f tot en met 334dd, op volgorde. -/
def splitsingArtikelen : List String := ["f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q", "r", "s", "t", "u", "v", "w", "x", "y", "z", "aa", "bb", "cc", "dd"]

/-- Art. 2:334ii lid 3, tweede zin: op de groepsmaatschappij rusten de verplichtingen van de verkrijger uit "de artikelen 334f tot en met 334dd en 334ee1 lid 1", "met uitzondering van … de artikelen 334k tot en met 334m en 334q leden 2 en 4"; "de artikelen 334s, 334t en 334u lid 7 gelden voor haar niet". Art. 2:334aa lid 4 staat in
`Splitsing.accountantsMogen`. -/
@[artikel "2:334ii" 3]
def SplitsingBepaling.ookVoorGroepsmaatschappij (b : SplitsingBepaling) : Bool :=
  (splitsingArtikelen.contains b.artikel && !["k", "l", "m", "s", "t"].contains b.artikel && !(b.artikel == "q" && (b.lid == 2 || b.lid == 4)) && !(b.artikel == "u" && b.lid == 7)) || (b.artikel == "ee1" && b.lid == 1)

/-- Art. 2:334ii lid 2, tweede zin: "De artikelen 334m, leden 1 tot en met 4, 334ee en 334ff zijn op het besluit van de groepsmaatschappij van overeenkomstige toepassing." -/
@[artikel "2:334ii" 2]
def SplitsingBepaling.voorBesluitGroepsmaatschappij (b : SplitsingBepaling) : Bool := (b.artikel == "m" && decide (1 ≤ b.lid) && decide (b.lid ≤ 4)) || b.artikel == "ee" || b.artikel == "ff"

/-- Art. 2:334ii lid 3, derde zin: "De artikelen 334f lid 2 onder b, 334x lid 3, 334y onder b en 334ee1 lid 1 gelden alsdan niet voor de verkrijgende vennootschap." -/
@[artikel "2:334ii" 3]
def SplitsingBepaling.nietVoorVerkrijger (b : SplitsingBepaling) : Bool := (b.artikel == "f" && b.lid == 2 && b.onder == "b") || (b.artikel == "x" && b.lid == 3) || (b.artikel == "y" && b.onder == "b") || (b.artikel == "ee1" && b.lid == 1)

/-- Art. 2:334ii lid 2 en 3: wie zich bij deze verkrijger aan deze bepaling moet houden: hijzelf, de groepsmaatschappij, of allebei. -/
@[artikel "2:334ii" 2, artikel "2:334ii" 3]
def Splitsingsverkrijger.dragers (v : Splitsingsverkrijger) (b : SplitsingBepaling) : List Nat := match v.groep with
  | none => [v.nummer]
  | some g => (if b.nietVoorVerkrijger then [] else [v.nummer]) ++ if b.ookVoorGroepsmaatschappij || b.voorBesluitGroepsmaatschappij then [g.nummer] else []

/-- Voor voorbeelden: bestaande bv 2, helemaal van haar moeder 5, verkrijgt, en de moeder geeft de aandelen. -/
def splitsingViaMoeder (vorm : Rechtsvorm) : Splitsingsverkrijger := splitsingBestaand 2 .beslotenVennootschap [5] (.doorGroepsmaatschappij (fusiePartij 5 vorm [4]))

/-- **Geeft de moeder van de verkrijger de aandelen, dan doet zij bijna overal naast hem mee.** Alleen zij trekt aandelen in en laat de nieuwe aandeelhouders in haar winst delen; alleen hij is aansprakelijk voor oude schulden en geeft schuldeisers een waarborg. Haar eigen besluit volgt dezelfde regels als het zijne, behalve die over stichtingen. -/
theorem art2_334ii_lid3_verdeling : let d (b : SplitsingBepaling) := (splitsingViaMoeder .naamlozeVennootschap).dragers b; let g := (splitsingBestaand 2 .beslotenVennootschap [5] .aanHouders).dragers
    [SplitsingBepaling.mk "f" 1 "", ⟨"f", 2, "a"⟩, ⟨"g", 1, ""⟩, ⟨"h", 3, ""⟩, ⟨"i", 1, ""⟩, ⟨"n", 3, ""⟩, ⟨"n", 4, ""⟩, ⟨"p", 1, ""⟩, ⟨"q", 1, ""⟩, ⟨"q", 3, ""⟩, ⟨"u", 6, ""⟩, ⟨"x", 2, ""⟩, ⟨"y", 0, "a"⟩, ⟨"aa", 1, ""⟩, ⟨"bb", 1, ""⟩, ⟨"cc", 1, ""⟩, ⟨"dd", 0, ""⟩].all (d · == [2, 5]) = true ∧
    [SplitsingBepaling.mk "m" 1 "", ⟨"m", 4, ""⟩, ⟨"ee", 1, ""⟩, ⟨"ee", 3, ""⟩, ⟨"ff", 3, ""⟩].all (d · == [2, 5]) = true ∧ [SplitsingBepaling.mk "f" 2 "b", ⟨"x", 3, ""⟩, ⟨"y", 0, "b"⟩, ⟨"ee1", 1, ""⟩].all (d · == [5]) = true ∧
    [SplitsingBepaling.mk "k" 0 "", ⟨"l", 1, ""⟩, ⟨"m", 5, ""⟩, ⟨"q", 2, ""⟩, ⟨"q", 4, ""⟩, ⟨"s", 2, ""⟩, ⟨"t", 1, ""⟩, ⟨"u", 7, ""⟩, ⟨"e", 1, ""⟩, ⟨"ee1", 3, ""⟩, ⟨"hh", 1, ""⟩].all (d · == [2]) = true ∧ g ⟨"x", 3, ""⟩ = [2] ∧ g ⟨"k", 0, ""⟩ = [2] := by decide

/-- **Bij een fusie is de verdeling net anders.** Wie een bijzonder recht had, kan bij een fusie alleen bij de moeder terecht (art. 2:320 geldt niet voor de verkrijger), en bij een splitsing ook bij de verkrijger (art. 2:334p). De opgave aan andere registers hoeft de moeder bij een fusie niet te doen (art. 2:318 lid 4); art. 2:334ii zegt dat
niet van art. 2:334n lid 4. -/
theorem art2_334ii_333a_verschil : let d := (splitsingViaMoeder .naamlozeVennootschap).dragers; let f := fusieGroepsvoorbeeld.dragers (fusieMoeder .naamlozeVennootschap)
    f (.art 320 1) = [5] ∧ d ⟨"p", 1, ""⟩ = [2, 5] ∧ f (.art 318 4) = [1] ∧ d ⟨"n", 4, ""⟩ = [2, 5] ∧ f (.art 325 3) = [5] ∧ d ⟨"x", 3, ""⟩ = [5] ∧ f (.art 316 1) = [1] ∧ d ⟨"k", 0, ""⟩ = [2] := by decide

/-- **Het voorstel laat de statuten zien van wie de aandelen geeft** (art. 2:334f lid 2 onder b met 2:334ii lid 3). Geeft de moeder ze, dan die van haar en niet die van de verkrijger; haar naam, bestuur en goodwill staan er ook in. -/
theorem art2_334ii_lid3_vermeldingen : let z (t : Splitsingstoekenning) : Splitsing := { splitsingZuiver with verkrijgers := [splitsingBestaand 2 .beslotenVennootschap [5] t, splitsingNieuw 3 .beslotenVennootschap .aanHouders] }; let moeder := (z (splitsingViaMoeder .naamlozeVennootschap).toekenning).vermeldingen splitsingKaleFeiten
    let zelf := (z .aanHouders).vermeldingen splitsingKaleFeiten
    [Splitsingsvermelding.statutenNu 5, .statutenNaSplitsing 5, .rechtsvormNaamEnZetel 5, .bestuurNaSplitsing 5, .goodwill 5, .uitkeerbareReserves 5, .proFormaRekening 5, .rechtsvormNaamEnZetel 2, .bestuurNaSplitsing 2].all moeder.contains = true ∧
    moeder.contains (.statutenNu 2) = false ∧ moeder.contains (.statutenNaSplitsing 2) = false ∧ zelf.contains (.statutenNu 2) = true ∧ zelf.contains (.statutenNaSplitsing 2) = true ∧ zelf.contains (.statutenNu 5) = false ∧
    ((z (splitsingViaMoeder .naamlozeVennootschap).toekenning).vermeldingen { splitsingKaleFeiten with raadNa := [5] }).contains (.raadNaSplitsing 5) = true ∧ moeder.any (fun m => match m with | .cijfersVanaf 5 _ | .waardeDeel 5 _ _ => true | _ => false) = false := by decide +kernel

/-! ## Het kapitaal van de nv die blijft (art. 2:334w) -/

/-- Wat een splitsende nv na de splitsing moet kunnen dekken. -/
@[artikel "2:334w", artikel "2:334aa" 2]
structure Splitsingskapitaal where
  /-- "het gestorte en opgevraagde deel van het kapitaal". -/
  gestortEnOpgevraagd : Nat
  /-- "de reserves die de vennootschap onmiddellijk na de splitsing krachtens de wet of de statuten moet aanhouden". -/
  reservesWet : Nat
  reservesStatuten : Nat
  deriving DecidableEq, Repr

/-- De reserves samen. -/
def Splitsingskapitaal.reserves (k : Splitsingskapitaal) : Nat := k.reservesWet + k.reservesStatuten

/-- Art. 2:334w en 2:334aa lid 2: het gaat om "de voortbestaande splitsende naamloze vennootschap". -/
@[artikel "2:334w", artikel "2:334aa" 2]
def Splitsing.nvBlijft (s : Splitsing) : Bool := s.splitser.vorm == .naamlozeVennootschap && !s.houdtOp

/-- De stand van de splitsende rechtspersoon vlak na de splitsing: wat hij houdt, met de aandelen die hij krijgt. -/
@[artikel "2:334w"]
def Splitsing.standNa (s : Splitsing) (k : Splitsingskapitaal) : Vermogensstand := { eigenVermogen := s.waardeNa s.splitser.nummer + s.waardeAandelen false, gestortEnOpgevraagd := k.gestortEnOpgevraagd, verplichteReserves := k.reserves }

/-- Art. 2:334w: "Ten tijde van de splitsing" is wat de nv houdt, met de aandelen die zij krijgt, "ten minste" het gestorte en opgevraagde kapitaal met de verplichte reserves waard. `k`: `none` is niet opgegeven, en dan is het niet in orde. -/
@[artikel "2:334w"]
def Splitsing.kapitaalGedekt (s : Splitsing) (k : Option Splitsingskapitaal) : Bool :=
  !s.nvBlijft || k.any fun k => let st := s.standNa k; titel7Gedekt st.eigenVermogen st.gestortEnOpgevraagd st.verplichteReserves 0

/-- **Een nv mag zich niet leegsplitsen, een bv wel.** Houdt de nv 50 over en krijgt zij aandelen van 30, dan kan zij 45 aan kapitaal, 20 aan wettelijke en 15 aan statutaire reserve dekken, en geen euro meer. Elk van de drie telt. Is het kapitaal niet opgegeven, dan is het niet goed. Houdt de nv op te bestaan, dan is er niets
te dekken. Een vergeten schuld telt mee. -/
theorem art2_334w_leeg : let u (v : Rechtsvorm) : Splitsing := { splitsingUitzakking with splitser := fusiePartij 1 v [9] }; let nv := Rechtsvorm.naamlozeVennootschap; let k := Splitsingskapitaal.mk 45 20 15
    (u nv).kapitaalGedekt (some k) = true ∧ (u nv).kapitaalGedekt (some { k with gestortEnOpgevraagd := 46 }) = false ∧ (u nv).kapitaalGedekt (some { k with reservesWet := 21 }) = false ∧ (u nv).kapitaalGedekt (some { k with reservesStatuten := 16 }) = false ∧ (u nv).kapitaalGedekt none = false ∧
    (u .beslotenVennootschap).kapitaalGedekt none = true ∧ ({ splitsingZuiver with splitser := fusiePartij 1 nv [9] } : Splitsing).kapitaalGedekt none = true ∧
    ({ u nv with beschrijving := { splitsingLening none with waarde := 1 } :: (u nv).beschrijving } : Splitsing).kapitaalGedekt (some k) = false ∧ ((u nv).standNa { k with gestortEnOpgevraagd := 40 }).vrij = 5 := by decide

/-! ## Wat de akte en het voorstel over de aandelen zeggen (art. 2:334x, 2:334y en 2:334cc) -/

/-- Wat er over de aandelen bij één verkrijger is bepaald. Kent een groepsmaatschappij ze toe, dan gaat het over haar aandelen. -/
@[artikel "2:334x" 1, artikel "2:334x" 2, artikel "2:334x" 3, artikel "2:334y"]
structure Splitsingsruil where
  /-- Geld en schuldvorderingen krachtens de ruilverhouding. -/
  geld : Nat
  schuldvorderingen : Nat
  /-- Het nominale bedrag van de toegekende aandelen als niemand schadeloosstelling vraagt. `none`: niet opgegeven. -/
  nominaalToegekend : Option Nat
  /-- Het deel daarvan dat nog moet worden gestort. -/
  nogTeStorten : Nat
  intrekking : Option Titel7Intrekking
  /-- Aandelen in het kapitaal van de toekenner die in de beschrijving staan: de naam van het vermogensbestanddeel, hoeveel, en hun nominale bedrag samen. Wie ze krijgt, zegt de beschrijving. -/
  eigenInBeschrijving : List (String × Nat × Nat)
  /-- De prijzen waarvan de ruilverhouding afhangt. -/
  koersen : List Titel7Koersafspraak
  /-- De ruilverhouding per soort en aanduiding, en de schadeloosstelling voor een oud aandeel. -/
  groepen : List Titel7Aandelengroep
  deriving DecidableEq, Repr

/-- Wat er over alle aandelen is bepaald. -/
@[artikel "2:334x" 2, artikel "2:334cc" 1]
structure Splitsingsaandelen where
  /-- Per verkrijger, met zijn nummer. -/
  ruil : List (Nat × Splitsingsruil)
  /-- Art. 2:334cc lid 1: per aandeelhouder van welke verkrijgers hij aandeelhouder wordt. `none`: de akte bepaalt daarover niets. -/
  verdeling : Option (List (Nat × List Nat))
  deriving DecidableEq, Repr

/-- Wat er bij deze verkrijger is bepaald. `none`: niets. -/
def Splitsingsaandelen.bij (a : Splitsingsaandelen) (v : Splitsingsverkrijger) : Option Splitsingsruil := a.ruil.lookup v.nummer

/-- De ruilverhoudingen bij deze verkrijger. -/
def Splitsingsaandelen.groepenBij (a : Splitsingsaandelen) (v : Splitsingsverkrijger) : List Titel7Aandelengroep := ((a.bij v).map (·.groepen)).getD []

/-- Art. 2:334y onder e: wat er over de schadeloosstelling per oud aandeel is bepaald. Die is voor alle verkrijgers dezelfde; spreken twee opgaven elkaar tegen, dan is er niets bepaald (`titel7GroepVan`). -/
@[artikel "2:334y", artikel "2:334ee1" 2]
def Splitsingsaandelen.waardegroepen (a : Splitsingsaandelen) : List Titel7Aandelengroep := ((a.ruil.flatMap (·.2.groepen)).filter (·.waarde.isSome)).map fun g => { g with ruil := none, nominaalNieuw := none }

/-- Dezelfde feiten zoals art. 2:325 en 2:326 ze bij een fusie gebruiken. -/
@[artikel "2:334y"]
def Splitsingsruil.alsFeiten (r : Splitsingsruil) (waarden : List Titel7Aandelengroep) : Titel7Aandelenfeiten :=
  { geld := r.geld, schuldvorderingen := r.schuldvorderingen, nominaalToegekend := r.nominaalToegekend, nogTeStorten := r.nogTeStorten, intrekking := r.intrekking, koersen := r.koersen, groepen := waarden, raadGroepNaFusie := false }

/-- De vennootschappen en alle aandelen, met de houders uit de partijen (`Fusie.alleBezit`, dat alleen naar de partijen kijkt). -/
@[artikel "2:334ff" 3, artikel "2:334ii" 2]
def Splitsing.concern (s : Splitsing) (c : Concern) : Concern := { c with belangen := ({ partijen := s.deelnemers, verkrijger := .partij s.splitser.nummer } : Fusie).alleBezit c }

/-- De aandelen in de splitsende vennootschap. Zijn haar houders niet bekend, dan de aandelen die wel zijn opgegeven. -/
@[artikel "2:334e" 1]
def Splitsing.aandelen (s : Splitsing) (c : Concern) : List Belang := (if s.splitser.houders.isEmpty then c else s.concern c).belangen.filter (·.van == s.splitser.nummer)

/-- Art. 2:334e met 2:334cc, 2:334ee1 en 2:334ii: wat iedere houder heeft, zoals `Splitsing.wordtHouder` het nodig heeft. `weg`: hoeveel aandelen van deze houder, soort en aanduiding vervallen (art. 2:334ee1 lid 3); heeft hij er op meer manieren, dan gaat dat van de eerste af. -/
@[artikel "2:334e" 1, artikel "2:334e" 3, artikel "2:334cc" 1, artikel "2:334ee1" 3]
def Splitsing.belangenUit (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) (weg : Belang → Nat) : List Splitsingsbelang :=
  let bs := s.aandelen c
  bs.map fun b =>
    let eerder := ((bs.takeWhile (· != b)).filter fun x => x.houder == b.houder && x.titel7Soort == b.titel7Soort && x.aanduiding == b.aanduiding).map (·.aantal.getD 0)
    let over := weg b - eerder.sum
    { houder := b.houder, houding := b.houding, aandelen := b.aantal.map (· - over), ruil := s.verkrijgers.filterMap fun v => ((titel7GroepVan (a.groepenBij v) b).bind (·.verhouding)).map (v.nummer, ·)
      uitkomst := { alleenBij334cc := a.verdeling.map fun d => (d.lookup b.houder).getD [], schadeloos334ee1 := decide (0 < over) && b.aantal.any (· ≤ over), uitgetreden334qq := [] } }

/-- Voor voorbeelden: aandelen van persoon `houder` in bv 1. -/
def splitsingAandelen (houder : Nat) (soort : Titel7Aandeelsoort) (aantal : Nat) : Belang := { fusieAandelen houder soort aantal with van := 1 }

/-- Een ruilverhouding voor deze soort aandelen in bv 1, met nieuwe aandelen van 1 euro. -/
def splitsingVerhouding (soort : Titel7Aandeelsoort) (nieuw oud : Nat) : Titel7Aandelengroep := { vennootschap := 1, soort, ruil := some (nieuw, oud), nominaalNieuw := some 1 }

/-- Een verkrijger kent voor `nominaal` euro toe, en verder niets bijzonders. -/
def splitsingRuil (nominaal : Nat) (groepen : List Titel7Aandelengroep) : Splitsingsruil :=
  { geld := 0, schuldvorderingen := 0, nominaalToegekend := some nominaal, nogTeStorten := 0, intrekking := none, eigenInBeschrijving := [], koersen := [], groepen }

/-- Bij bv 2 en 3 één nieuw aandeel voor elk oud gewoon aandeel, 100 in totaal. -/
def splitsingGewoneAandelen : Splitsingsaandelen := { ruil := [2, 3].map (·, splitsingRuil 100 [splitsingVerhouding .gewoon 1 1]), verdeling := none }

/-! ## Evenredig, of alleen nieuwe dochters (art. 2:334hh) -/

/-- Deze aandelen leveren bij deze verkrijger hoe dan ook niets op (art. 2:334e lid 2, `Splitsing.eigenAandeel`). -/
@[artikel "2:334e" 2, artikel "2:334x" 4]
def Splitsing.zonderRuil (s : Splitsing) (v : Splitsingsverkrijger) (b : Belang) : Bool := s.eigenAandeel { splitsingBelang b.houder with houding := b.houding } v

/-- Wat deze houder voor zijn aandelen van één soort en aanduiding bij deze verkrijger krijgt: (nieuw nominaal bedrag, oud nominaal bedrag). `none`: dat is niet bekend, of het gaat niet precies op. -/
@[artikel "2:334hh" 2]
def Splitsing.ruiltPrecies (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) (v : Splitsingsverkrijger) (b : Belang) : Option (Nat × Nat) :=
  let zelfde := (s.aandelen c).filter fun x => x.houder == b.houder && x.titel7Soort == b.titel7Soort && x.aanduiding == b.aanduiding && !s.zonderRuil v x
  (titel7GroepVan (a.groepenBij v) b).bind fun g => g.verhouding.bind fun (nieuw, oud) => g.nominaalNieuw.bind fun nominaal => (titel7AantalVan zelfde).bind fun n =>
    if n * nieuw % oud == 0 then some (n * nieuw / oud * nominaal, (zelfde.map (·.kapitaal)).sum) else none

/-- Art. 2:334hh lid 2: "de aandeelhouders van de splitsende vennootschap" worden aandeelhouder van alle verkrijgers, die allemaal "bij de splitsing worden opgericht", "evenredig aan hun aandeel in de splitsende vennootschap". -/
@[artikel "2:334hh" 2]
def Splitsing.evenredig (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) : Bool :=
  s.splitser.vennootschap && !s.verkrijgers.isEmpty && s.verkrijgers.all fun v => v.opgericht && titel7NvOfBv v.vorm && v.toekenning == .aanHouders && a.verdeling.all (·.all (·.2.contains v.nummer)) &&
    if s.splitser.houders.isEmpty then match a.groepenBij v with
      | [g] => g.verhouding.any fun (nieuw, oud) => nieuw % oud == 0
      | _ => false
    else
      let bs := (s.aandelen c).filter (!s.zonderRuil v ·); let ruil := (titel7PerHouder bs).map (s.ruiltPrecies c a v); let paren := ruil.filterMap id
      (bs.map (·.houder)).eraseDups.length == 1 || (ruil.all (·.isSome) && decide (0 < (paren.map (·.1)).sum) && paren.all fun (nieuw, oud) => decide (0 < oud) && nieuw * (paren.map (·.2)).sum == oud * (paren.map (·.1)).sum)

/-- **Evenredig is precies evenredig.** Aandeelhouders 8 en 9 met 60 en 40 van de 100 krijgen in elke nieuwe bv 60 en 40. Krijgt 9 er in een van de twee anderhalf keer zoveel, gaat de ruil niet op, of krijgt ieder een eigen bv, dan is het niet evenredig. Een bestaande verkrijger telt niet. Is persoon 9 enig aandeelhouder, dan hoeft er niets te
worden gerekend. Van een beurs-nv weet niemand wie de aandeelhouders zijn; twee nieuwe voor één oud aandeel is dan evenredig, één voor twee niet. -/
theorem art2_334hh_lid2_evenredig : let bv := Rechtsvorm.beslotenVennootschap; let z : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 bv [8, 9] }; let g := Titel7Aandeelsoort.gewoon; let c (n m : Nat) : Concern := ⟨[], [splitsingAandelen 8 g n, splitsingAandelen 9 g m]⟩
    let a (x y : Nat × Nat) (d : Option (List (Nat × List Nat))) : Splitsingsaandelen := { ruil := [(2, splitsingRuil 100 [splitsingVerhouding g x.1 x.2]), (3, splitsingRuil 100 [splitsingVerhouding g y.1 y.2])], verdeling := d }
    let preferent : Concern := ⟨[], [splitsingAandelen 8 g 60, { splitsingAandelen 9 g 40 with aanduiding := "P" }]⟩; let p (k : Nat) : Splitsingsaandelen := { ruil := [2, 3].map (·, splitsingRuil 100 [splitsingVerhouding g 2 1, { splitsingVerhouding g k 2 with aanduiding := "P" }]), verdeling := none }
    let beurs : Splitsing := { z with splitser := fusiePartij 1 .naamlozeVennootschap [] }; let leeg : Concern := ⟨[], []⟩
    z.evenredig (c 60 40) (a (1, 1) (1, 2) none) = true ∧ z.evenredig (c 61 39) (a (1, 1) (1, 2) none) = false ∧ z.evenredig preferent (p 4) = true ∧ z.evenredig preferent (p 6) = false ∧ z.evenredig leeg splitsingGewoneAandelen = false ∧
    z.evenredig (c 60 40) (a (1, 1) (1, 1) (some [(8, [2]), (9, [3])])) = false ∧ z.evenredig (c 60 40) (a (1, 1) (1, 1) (some [(8, [2, 3]), (9, [2, 3])])) = true ∧
    splitsingZuiver.evenredig leeg { ruil := [], verdeling := none } = true ∧ splitsingUitzakking.evenredig leeg splitsingGewoneAandelen = false ∧ splitsingNaarBestaande.evenredig leeg splitsingGewoneAandelen = false ∧
    beurs.evenredig leeg (a (2, 1) (1, 1) none) = true ∧ beurs.evenredig leeg (a (2, 1) (1, 2) none) = false ∧ ({ z with splitser := fusiePartij 1 bv [1, 8, 9] } : Splitsing).evenredig (c 60 40) (a (1, 1) (1, 2) none) = true := by decide +kernel

/-- De regels die art. 2:334hh opzij kan zetten, en de andere artikelen van afdeling 5. -/
@[artikel "2:334v", artikel "2:334hh" 1, artikel "2:334hh" 2]
inductive SplitsingAfdeling5 where
  /-- Uit afdeling 4: de goedkeuring en handtekening van de commissarissen (art. 2:334f lid 4, eerste zin), de toelichting met verse cijfers (art. 2:334g) en het nieuws (art. 2:334i). -/
  | raad334f | toelichting334g | nieuws334i
  | kapitaal334w | ruilverhouding334x | voorstel334y | toelichting334z | accountant334aa | inbreng334bb | verdeling334cc | inzage334dd | besluit334ee | schadeloosstelling334ee1 | bestuursbesluit334ff | groepsmaatschappij334ii
  deriving DecidableEq, Repr

/-- Art. 2:334v en 2:334hh: deze regel geldt voor deze splitsing. Lid 1 (alleen nieuwe dochters, `Splitsing.alleenNieuweDochters`) zet "de artikelen 334f lid 4 eerste zin, 334w en 334y tot en met 334aa" opzij; lid 2 (evenredig) "de artikelen 334g, 334i en 334y tot en met 334bb". -/
@[artikel "2:334v", artikel "2:334hh" 1, artikel "2:334hh" 2]
def Splitsing.afdeling5 (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) (x : SplitsingAfdeling5) : Bool :=
  ([SplitsingAfdeling5.raad334f, .toelichting334g, .nieuws334i].contains x || art2_334v_geldt s) &&
    !(s.alleenNieuweDochters && [SplitsingAfdeling5.raad334f, .kapitaal334w, .voorstel334y, .toelichting334z, .accountant334aa].contains x) &&
    !(s.evenredig c a && [SplitsingAfdeling5.toelichting334g, .nieuws334i, .voorstel334y, .toelichting334z, .accountant334aa, .inbreng334bb].contains x)

/-- Alle regels van `SplitsingAfdeling5`. -/
def SplitsingAfdeling5.alle : List SplitsingAfdeling5 :=
  [.raad334f, .toelichting334g, .nieuws334i, .kapitaal334w, .ruilverhouding334x, .voorstel334y, .toelichting334z, .accountant334aa, .inbreng334bb, .verdeling334cc, .inzage334dd, .besluit334ee, .schadeloosstelling334ee1, .bestuursbesluit334ff, .groepsmaatschappij334ii]

/-- **Wie alleen een nieuwe dochter opricht, kan zonder accountant en zonder zijn commissarissen, maar moet het wel uitleggen; wie zijn aandeelhouders evenredig bedient, hoeft niets uit te leggen, maar heeft zijn commissarissen wel nodig.** Het kapitaal van een nv moet alleen in het tweede geval gedekt blijven, en de inbreng in een nieuwe nv alleen in
het eerste worden beschreven. Bij twee vreemde aandeelhouders die elk een eigen bv krijgen, geldt alles. Splitst een vereniging zich in verenigingen, dan blijft alleen afdeling 4 over. -/
theorem art2_334hh_watVervalt : let weg (s : Splitsing) := SplitsingAfdeling5.alle.filter (!s.afdeling5 ⟨[], []⟩ { ruil := [], verdeling := none } ·); let z := splitsingZuiver; let v (k : List Splitsingsverkrijger) : Splitsing := { z with splitser := fusiePartij 1 .vereniging [7], verkrijgers := k }
    weg splitsingUitzakking = [.raad334f, .kapitaal334w, .voorstel334y, .toelichting334z, .accountant334aa] ∧ weg z = [.toelichting334g, .nieuws334i, .voorstel334y, .toelichting334z, .accountant334aa, .inbreng334bb] ∧
    weg { z with splitser := fusiePartij 1 .beslotenVennootschap [8, 9] } = [] ∧ weg splitsingNaarBestaande = [] ∧ weg (v splitsingUitzakking.verkrijgers) = [.raad334f, .kapitaal334w, .voorstel334y, .toelichting334z, .accountant334aa] ∧
    weg (v [splitsingNieuw 2 .vereniging .aanHouders]) = SplitsingAfdeling5.alle.drop 3 := by decide +kernel

/-- **Bij een fusie telt wie alles had, bij een splitsing wat er nieuw is.** Neemt een bv haar volle dochter over, dan vallen accountant en ruilverhouding weg (art. 2:333 lid 1). Splitst een volle dochter zich in haar moeder en een nieuwe bv, dan niet: art. 2:334hh kent dat geval niet. -/
theorem art2_334hh_333 : let bv := Rechtsvorm.beslotenVennootschap; let f : Fusie := { partijen := [fusiePartij 2 bv [8], fusiePartij 1 bv [2]], verkrijger := .partij 2 }; let s : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 bv [2], verkrijgers := [splitsingBestaand 2 bv [8] .geen, splitsingNieuw 3 bv .aanHouders] }
    f.afdeling3 .verkrijger ⟨[], []⟩ .accountant328 = false ∧ s.toegestaan [] = true ∧ s.afdeling5 ⟨[], []⟩ splitsingGewoneAandelen .accountant334aa = true := by decide +kernel

/-! ## De ruilverhouding (art. 2:334x) -/

/-- Er is een ruilverhouding van aandelen: een vennootschap splitst zich, en haar aandeelhouders krijgen ergens aandelen. -/
@[artikel "2:334x" 1, artikel "2:334y", artikel "2:334z", artikel "2:334aa" 1]
def Splitsing.heeftRuil (s : Splitsing) : Bool := s.splitser.vennootschap && s.verkrijgers.any (·.kentToeAanHouders)

/-- Art. 2:334x lid 1: de ruilverhouding mag van deze prijs afhangen: die van de aandelen of certificaten "in het kapitaal van een splitsende vennootschap", "op dat handelsplatform" en op dagen "gelegen voor de dag waarop de splitsing van kracht wordt" (`Titel7Koersafspraak.mag`). `genoteerd`: waar die aandelen en certificaten worden
verhandeld. -/
@[artikel "2:334x" 1]
def Splitsing.koersafspraakMag (s : Splitsing) (k : Titel7Koersafspraak) (genoteerd : Notering × Notering) (vanKracht : Dag) : Bool := s.splitser.vennootschap && k.vennootschap == s.splitser.nummer && k.mag genoteerd.1 genoteerd.2 vanKracht

/-- **Bij een splitsing telt alleen de beurskoers van wie zich splitst, bij een fusie die van elk van beide.** De koers van de dag van de akte kan nog, die van de dag erna niet. -/
theorem art2_334x_lid1_koers : let m := Notering.gereglementeerdeMarkt; let akte := Datum.nr ⟨2026, 10, 2⟩; let k (n : Nat) (d : Dag) : Titel7Koersafspraak := { vennootschap := n, van := .aandelen, markt := m, tijdstippen := [d], inVoorstelBepaald := true }; let s := splitsingNaarBestaande
    s.koersafspraakMag (k 1 akte) (m, .geen) (titel7VanKracht akte) = true ∧ s.koersafspraakMag (k 1 (akte + 1)) (m, .geen) (titel7VanKracht akte) = false ∧ s.koersafspraakMag (k 2 akte) (m, .geen) (titel7VanKracht akte) = false ∧ s.koersafspraakMag (k 1 akte) (.geen, m) (titel7VanKracht akte) = false ∧
    s.koersafspraakMag { k 1 akte with van := .certificaten } (.geen, m) (titel7VanKracht akte) = true ∧ [1, 2].all (fun n => fusieVoorbeeld.koersafspraakMag .verkrijger (k n akte) (fun _ => (m, .geen)) (titel7VanKracht akte)) = true := by decide +kernel

/-- Art. 2:334x lid 4: dit aandeel "in het kapitaal van de splitsende vennootschap" vervalt: het wordt gehouden "door of voor rekening van een verkrijgende rechtspersoon of door of voor rekening van de splitsende vennootschap", en de splitsende vennootschap houdt op te bestaan. -/
@[artikel "2:334x" 4]
def Splitsing.vervaltDoor334x (s : Splitsing) (b : Belang) : Bool := s.houdtOp && s.splitser.vennootschap && b.van == s.splitser.nummer && titel7AandeelVervalt (s.splitser.nummer :: s.ontvangers) b.houder b.houding

/-- **Blijft de gesplitste bv bestaan, dan houdt de verkrijger zijn aandelen in haar.** Verdwijnt zij, dan vervallen die, ook als een ander ze voor hem houdt. Bij een fusie vervallen zij altijd (art. 2:325 lid 4). Dat hij er geen aandelen in zichzelf voor krijgt, geldt in beide gevallen (art. 2:334e lid 2). -/
theorem art2_334x_lid4_aandelen : let z := splitsingNaarBestaande; let blijft : Splitsing := { z with beschrijving := splitsingVoorraad (some 1) :: z.beschrijving.take 2 ++ [splitsingVoorraad (some 3)] }; let b (h : Nat) := splitsingAandelen h .gewoon 10; let voor (n : Nat) : Belang := { b 7 with houding := .voorRekeningVan n false }
    [b 1, b 2, b 3, voor 1, voor 2].all z.vervaltDoor334x = true ∧ [b 9, voor 9, { b 2 with van := 2 }].any z.vervaltDoor334x = false ∧ blijft.houdtOp = false ∧ [b 1, b 2, voor 2].any blijft.vervaltDoor334x = false ∧
    z.zonderRuil (splitsingBestaand 2 .beslotenVennootschap [8] .aanHouders) (b 2) = true ∧ blijft.zonderRuil (splitsingBestaand 2 .beslotenVennootschap [8] .aanHouders) (b 2) = true ∧
    ({ partijen := [fusiePartij 2 .beslotenVennootschap [8], fusiePartij 1 .beslotenVennootschap [2, 9]], verkrijger := .partij 2 } : Fusie).belangVervaltDoor325 .verkrijger (b 2) = true := by decide

/-! ## Stemrechtloze en winstrechtloze aandelen (art. 2:334ee1 lid 1) -/

/-- Art. 2:334ee1 lid 1: "Wanneer een van de verkrijgende vennootschappen, of … een groepsmaatschappij die de aandelen toekent, geen besloten vennootschap is". Eén is genoeg. -/
@[artikel "2:334ee1" 1, artikel "2:334ii" 3]
def Splitsing.nietAlleenBv (s : Splitsing) : Bool := s.verkrijgers.any fun v => titel7NvOfBv v.vorm && v.toekenner.2 != .beslotenVennootschap

/-- Voor wie eruit wil stappen, is een splitsing een fusie waarbij zijn vennootschap opgaat in een nieuwe: een nv als niet elke verkrijger een bv is, en anders een bv. Zo rekent art. 2:334ee1 met dezelfde regels als art. 2:330a. -/
@[artikel "2:334ee1" 1]
def Splitsing.uitstapfusie (s : Splitsing) : Fusie := { partijen := [s.splitser], verkrijger := .nieuw (s.splitser.nummer + 1) (if s.nietAlleenBv then .naamlozeVennootschap else .beslotenVennootschap) }

/-- De aandelen daarbij. Wat door art. 2:334x lid 4 vervalt, telt als aandelen van de splitsende vennootschap zelf: daarvoor is niets schadeloos te stellen. -/
@[artikel "2:334ee1" 1, artikel "2:334x" 4]
def Splitsing.uitstapconcern (s : Splitsing) (c : Concern) : Concern := { c with belangen := c.belangen.map fun b => if s.vervaltDoor334x b then { b with houding := .voorRekeningVan s.splitser.nummer true } else b }

/-- Art. 2:334ee1 lid 1: de aandelen waarvoor iemand schadeloosstelling kan vragen, als hij zo nodig ook tegenstemt (`Fusie.uittreedbaar`). -/
@[artikel "2:334ee1" 1]
def Splitsing.uittreedbaar (s : Splitsing) (c : Concern) : List Belang := s.uitstapfusie.uittreedbaar .verkrijger (s.uitstapconcern c)

/-- Art. 2:334y onder e en f: die aandelen per soort en aanduiding, met het bedrag per aandeel. -/
@[artikel "2:334y", artikel "2:334ee1" 2]
def Splitsing.uittreedgroepen (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) : List Titel7Uittreedgroep := s.uitstapfusie.uittreedgroepen .verkrijger (s.uitstapconcern c) a.waardegroepen

/-- **Eén nv tussen de verkrijgers is genoeg om te kunnen uitstappen, ook als alle andere bv's zijn.** Dat kan de houder van stemloze aandelen altijd, en die van winstrechtloze als hij tegenstemt. Ook een moeder-nv die de aandelen geeft, telt, en dan telt de verkrijgende bv zelf niet. Zijn het allemaal bv's, dan kan niemand eruit. De verkrijger kan het ook
niet als zijn aandelen vervallen, en houdt hij ze, dan wel. -/
theorem art2_334ee1_lid1_eenNv : let bv := Rechtsvorm.beslotenVennootschap; let nv := Rechtsvorm.naamlozeVennootschap; let z (vs : List Splitsingsverkrijger) : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 bv [2, 7, 8, 9], verkrijgers := vs }; let n (i : Nat) (v : Rechtsvorm) := if i == 2 then splitsingBestaand 2 v [6] .aanHouders else splitsingNieuw i v .aanHouders
    let c : Concern := ⟨[], [splitsingAandelen 9 .stemrechtloos 10, splitsingAandelen 8 .winstrechtloos 20, splitsingAandelen 7 .gewoon 30, splitsingAandelen 2 .stemrechtloos 5]⟩; let wie (s : Splitsing) := (s.uittreedbaar c).map (·.houder)
    wie (z [n 2 bv, n 3 nv]) = [8, 9] ∧ wie (z [n 2 bv, n 3 bv]) = [] ∧ wie (z [n 2 nv, n 3 nv]) = [8, 9] ∧ wie (z [splitsingViaMoeder nv, n 3 bv]) = [8, 9] ∧ wie (z [splitsingViaMoeder bv, n 3 bv]) = [] ∧ wie { z [n 2 bv, n 3 nv] with beschrijving := splitsingLening (some 1) :: splitsingZuiver.beschrijving } = [2, 8, 9] ∧
    wie { z [n 2 bv, n 3 nv] with splitser := fusiePartij 1 nv [2, 7, 8, 9] } = [] ∧ Titel7Aandeelsoort.winstrechtloos.kanUittreden nv false = false := by decide +kernel

/-! ## Hoeveel er wordt toegekend, en wat daarbij mag (art. 2:334x lid 2 en 3) -/

/-- Art. 2:334x lid 2 en 3: het nominale bedrag van "de door de betrokken vennootschap toegekende aandelen" bij deze verkrijger: de opgave, min wat er niet komt omdat oude aandelen vervallen (`weg`, art. 2:334ee1 lid 3). Krijgt niemand er iets, dan nul. `none`: niet opgegeven, of niet te berekenen. -/
@[artikel "2:334x" 2, artikel "2:334x" 3, artikel "2:334ee1" 3]
def Splitsing.toegekend (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) (weg : Belang → Nat) (v : Splitsingsverkrijger) : Option Nat :=
  if !v.kentToeAanHouders then (if v.alleAandelenNaarSplitser then (a.bij v).bind (·.nominaalToegekend) else some 0)
  else if !s.belangGaatOver (s.belangenUit c a weg) v then some 0
  else (a.bij v).bind fun r => r.nominaalToegekend.bind fun opgave =>
    (s.uitstapfusie.nietToegekendDoor330a .verkrijger (s.uitstapconcern c) r.groepen fun b => if a.verdeling.all fun d => (d.lookup b.houder).any (·.contains v.nummer) then weg b else 0).map (opgave - ·)

/-- Art. 2:334x lid 3 en 2:334ii lid 3: "een verkrijgende vennootschap", of in haar plaats de groepsmaatschappij, trekt bij de akte aandelen in haar kapitaal in "die zij zelf houdt of krachtens de akte van splitsing verkrijgt", nooit meer dan zij er heeft of krijgt, en samen "tot ten hoogste het bedrag van de aandelen die zij toekent". Wat zij
krachtens de akte krijgt, was van de splitsende vennootschap, en staat in de beschrijving. -/
@[artikel "2:334x" 3, artikel "2:334ii" 3]
def Splitsing.intrekkingMag (s : Splitsing) (c : Concern) (v : Splitsingsverkrijger) (r : Splitsingsruil) (toegekend : Nat) (i : Titel7Intrekking) : Bool :=
  let zelf := v.toekenner.1; let heeft := (s.concern c).belangen.filter fun b => b.van == zelf && b.houder == zelf
  let krijgt := r.eigenInBeschrijving.filter fun (naam, _) => s.beschrijving.any fun b => b.naam == naam && b.naar == some zelf
  let weg (h : Nat) := i.ingetrokken.filter (·.1 == h)
  (v.dragers ⟨"x", 3, ""⟩).contains i.inKapitaalVan && i.mag [zelf, s.splitser.nummer] toegekend &&
    ((weg zelf).isEmpty || ((titel7AantalVan heeft).any (((weg zelf).map (·.2.1)).sum ≤ ·) && decide (((weg zelf).map (·.2.2)).sum ≤ (heeft.map (·.kapitaal)).sum))) &&
    decide (((weg s.splitser.nummer).map (·.2.1)).sum ≤ (krijgt.map (·.2.1)).sum) && decide (((weg s.splitser.nummer).map (·.2.2)).sum ≤ (krijgt.map (·.2.2)).sum)

/-- **De verkrijger trekt in wat zij al had of met de akte krijgt.** Bv 2 heeft 30 eigen aandelen, en krijgt er 20 die bv 1 in haar had; die 50 kan zij inruilen voor nieuwe, als zij er genoeg toekent. Aandelen die een andere partij in haar houdt, mag zij niet intrekken; bij een fusie mag dat wel (art. 2:325 lid 3). Gaan de 20 naar
bv 3, dan blijven die bestaan. -/
theorem art2_334x_lid3_intrekken : let bv := Rechtsvorm.beslotenVennootschap; let v := splitsingBestaand 2 bv [2, 1, 3] .aanHouders; let pakket (n : Nat) : Splitsingsbestanddeel := { splitsingVoorraad (some n) with naam := "pakket" }
    let s (n : Nat) : Splitsing := { splitsingZuiver with verkrijgers := [v, splitsingBestaand 3 bv [8] .aanHouders], beschrijving := pakket n :: splitsingZuiver.beschrijving }; let c : Concern := ⟨[], [1, 2, 3].map fun h => { houder := h, van := 2, aantal := some 30, kapitaal := 300 }⟩
    let r : Splitsingsruil := { splitsingRuil 500 [] with eigenInBeschrijving := [("pakket", 20, 200)] }; let i (l : List (Nat × Nat × Nat)) : Titel7Intrekking := { bijAkte := true, inKapitaalVan := 2, ingetrokken := l }; let m (n t : Nat) (l : List (Nat × Nat × Nat)) := (s n).intrekkingMag c v r t (i l)
    m 2 500 [(2, 30, 300), (1, 20, 200)] = true ∧ m 2 499 [(2, 30, 300), (1, 20, 200)] = false ∧ m 2 900 [(2, 31, 300)] = false ∧ m 2 900 [(2, 30, 301)] = false ∧ m 2 900 [(1, 21, 200)] = false ∧ m 2 900 [(1, 20, 201)] = false ∧ m 3 900 [(1, 20, 200)] = false ∧ m 2 900 [(3, 1, 10)] = false ∧
    (s 2).intrekkingMag c v r 900 { i [(2, 1, 10)] with bijAkte := false } = false ∧ (s 2).intrekkingMag c v r 900 { i [(2, 1, 10)] with inKapitaalVan := 3 } = false ∧
    ({ partijen := [fusiePartij 2 bv [2, 1, 3], fusiePartij 3 bv [8], fusiePartij 1 bv [9]], verkrijger := .partij 2 } : Fusie).intrekkingMag .verkrijger c 900 (i [(3, 1, 10)]) = true := by decide +kernel

/-- Art. 2:334x lid 1–3 met 2:334e lid 1: bij elke verkrijger waar aandeelhouders aandelen krijgen, zijn die er ook echt, en mogen de koersafspraken, de bijbetaling ("een tiende van het nominale bedrag van de door de betrokken vennootschap toegekende aandelen", dus per vennootschap) en de intrekking. -/
@[artikel "2:334x" 1, artikel "2:334x" 2, artikel "2:334x" 3]
def Splitsing.ruilMag (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) (weg : Belang → Nat) (genoteerd : Notering × Notering) (vanKracht : Dag) : Bool :=
  !s.heeftRuil || (s.verkrijgers.filter (·.kentToeAanHouders)).all fun v => (a.bij v).any fun r => (s.toegekend c a weg v).any fun n =>
    decide (0 < n) && r.koersen.all (s.koersafspraakMag · genoteerd vanKracht) && titel7BijbetalingMag r.geld r.schuldvorderingen n && r.intrekking.all (s.intrekkingMag c v r n)

/-- **Een tiende bijbetalen mag per bv, niet over alle bv's samen.** Kent bv 2 voor 1.000 toe, dan mag er 100 bij, ook als bv 3 niets bijbetaalt. Geeft de akte ergens geen aandelen, of is het bedrag niet bekend, dan klopt zij niet. Wordt er voor 10 van de 100 oude aandelen geld gevraagd, dan komen er maar 90 nieuwe. -/
theorem art2_334x_lid2_tiende : let z : Splitsing := { splitsingZuiver with verkrijgers := [splitsingNieuw 2 .naamlozeVennootschap .aanHouders, splitsingNieuw 3 .beslotenVennootschap .aanHouders] }; let s := Titel7Aandeelsoort.stemrechtloos; let c : Concern := ⟨[], [splitsingAandelen 9 .gewoon 90, splitsingAandelen 9 s 10]⟩
    let g := [splitsingVerhouding .gewoon 10 1, splitsingVerhouding s 10 1]; let a (geld vordering : Nat) (n : Option Nat) : Splitsingsaandelen := { ruil := [(2, { splitsingRuil 1000 g with geld, schuldvorderingen := vordering, nominaalToegekend := n }), (3, splitsingRuil 1000 g)], verdeling := none }
    let mag (a : Splitsingsaandelen) (weg : Nat) := z.ruilMag c a (fun b => if b.titel7Soort == s then weg else 0) (.geen, .geen) 0; let v := splitsingNieuw 2 .naamlozeVennootschap .aanHouders
    mag (a 60 40 (some 1000)) 0 = true ∧ mag (a 61 40 (some 1000)) 0 = false ∧ mag (a 60 41 (some 1000)) 0 = false ∧ mag (a 0 0 none) 0 = false ∧ mag (a 0 0 (some 0)) 0 = false ∧ mag { a 0 0 (some 1000) with ruil := (a 0 0 (some 1000)).ruil.take 1 } 0 = false ∧
    mag (a 60 40 (some 1000)) 10 = false ∧ mag (a 50 40 (some 1000)) 10 = true ∧ z.toegekend c (a 0 0 (some 1000)) (fun b => if b.titel7Soort == s then 4 else 0) v = some 960 := by decide +kernel

/-! ## Het voorstel over de aandelen (art. 2:334y) -/

/-- Art. 2:334y: wat het voorstel in dit geval over de aandelen vermeldt. Onder a, b en c per verkrijger (met zijn nummer); de winst is die van wie de aandelen toekent (art. 2:334ii lid 3). Onder d, e en f bij de splitsende vennootschap; d geldt ook als een andere partij stemrechtloze of winstrechtloze aandelen heeft. -/
@[artikel "2:334y", artikel "2:334ii" 3]
def Splitsing.aandelenvermeldingen (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) : List (Nat × Titel7Aandelenvermelding) :=
  let bijzonder := (s.concern c).belangen.any fun b => s.deelnemers.any (fun p => p.nummer == b.van && p.vorm == .beslotenVennootschap) && b.titel7Soort != .gewoon
  let kaal := (splitsingRuil 0 []).alsFeiten []
  (if s.heeftRuil then (s.verkrijgers.filter (·.kentToeAanHouders)).flatMap fun v => ((((a.bij v).map (·.alsFeiten [])).getD kaal).vermeldingen (v.dragers ⟨"y", 0, "b"⟩) false []).map (v.nummer, ·) else []) ++
    ((kaal.vermeldingen [] bijzonder (s.uittreedgroepen c a)).filter (· != .ruilverhouding)).map (s.splitser.nummer, ·)

/-- Art. 2:334y onder a, c, e en f: een bedrag of aantal dat het voorstel bij deze verkrijger of bij de splitsende vennootschap noemt, is het goede. -/
@[artikel "2:334y"]
def Splitsing.vermeldingKlopt (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) (m : Nat × Titel7Aandelenvermelding) : Bool :=
  s.uitstapfusie.vermeldingKlopt .verkrijger (s.uitstapconcern c) (((a.ruil.lookup m.1).getD (splitsingRuil 0 [])).alsFeiten a.waardegroepen) m.2

/-- Art. 2:334y: wat het voorstel over de aandelen zegt, is volledig en klopt, en voor elke soort die schadeloosstelling kan vragen, is het bedrag goed vastgesteld (art. 2:334ee1 lid 2) en het aantal bekend. -/
@[artikel "2:334y", artikel "2:334ee1" 2]
def Splitsing.aandelenInVoorstel (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) (inVoorstel : List (Nat × Titel7Aandelenvermelding)) : Bool :=
  !s.afdeling5 c a .voorstel334y || ((s.aandelenvermeldingen c a).all inVoorstel.contains && inVoorstel.all (s.vermeldingKlopt c a) && (s.uittreedgroepen c a).all fun g => g.perAandeel.isSome && g.aantal.isSome)

/-- **Per nieuwe vennootschap staat erin hoeveel aandelen iemand krijgt en wanneer hij in haar winst deelt.** Kan iemand eruit stappen, dan staat erin wat hij per aandeel krijgt en hoeveel dat samen hoogstens is. Mist er één ding, of staat er een ander bedrag bij, dan is het voorstel niet goed. Brengt een bv haar bedrijf onder in een dochter, dan is niets hiervan nodig.
Krijgt ieder precies zijn eigen deel in nieuwe vennootschappen, dan ook niet (art. 2:334hh lid 2), zelfs niet wat iemand krijgt die er toch uit kan stappen. -/
theorem art2_334y_vermeldingen : let s := Titel7Aandeelsoort.stemrechtloos; let z : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 .beslotenVennootschap [8, 9], verkrijgers := [splitsingNieuw 2 .naamlozeVennootschap .aanHouders, splitsingNieuw 3 .beslotenVennootschap .aanHouders] }
    let c : Concern := ⟨[], [splitsingAandelen 8 .gewoon 90, splitsingAandelen 9 s 10]⟩; let w (b : Nat) : Titel7Aandelengroep := { splitsingVerhouding s 1 1 with waarde := some (fusieDeskundigen b) }; let g := [splitsingVerhouding .gewoon 1 1, w 50]; let h (b : Nat) := [splitsingVerhouding .gewoon 2 1, w b]
    let a (drie : List Titel7Aandelengroep) : Splitsingsaandelen := { ruil := [(2, { splitsingRuil 100 g with geld := 5, intrekking := some ⟨true, 2, [(2, 3, 3)]⟩ }), (3, splitsingRuil 100 drie)], verdeling := none }; let alle := z.aandelenvermeldingen c (a (h 50)); let goed := z.aandelenInVoorstel c (a (h 50))
    alle = [(2, .ruilverhouding), (2, .betalingen 5), (2, .winstVanaf 2), (2, .winstMate 2), (2, .intrekking 3), (3, .ruilverhouding), (3, .winstVanaf 3), (3, .winstMate 3), (1, .gevolgenStemOfWinstrechtloos), (1, .schadeloosstelling 1 s "" (some 50)), (1, .schadeloosstellingHoogstens (some 500))] ∧
    goed alle = true ∧ alle.all (fun m => !goed (alle.filter (· != m))) = true ∧ goed ((2, .betalingen 6) :: alle) = false ∧ goed ((3, .betalingen 5) :: alle) = false ∧ goed ((1, .schadeloosstelling 1 s "" (some 49)) :: alle) = false ∧ goed ((1, .schadeloosstellingHoogstens (some 499)) :: alle) = false ∧
    (let twee := a (h 60); z.aandelenInVoorstel c twee (z.aandelenvermeldingen c twee)) = false ∧ splitsingUitzakking.aandelenInVoorstel c (a g) [] = true ∧
    z.aandelenInVoorstel c (a g) [] = true ∧ z.uittreedbaar c = [splitsingAandelen 9 s 10] := by decide +kernel

/-- **Geeft de moeder de aandelen, dan vermeldt het voorstel vanaf wanneer iemand in háár winst deelt** (art. 2:334y onder b met 2:334ii lid 3). Heeft een bestaande verkrijger stemloze aandelen, dan staan de gevolgen daarvoor er ook in. -/
theorem art2_334y_moeder : let z : Splitsing := { splitsingZuiver with verkrijgers := [splitsingViaMoeder .beslotenVennootschap, splitsingNieuw 3 .beslotenVennootschap .aanHouders] }; let v := z.aandelenvermeldingen ⟨[], []⟩ splitsingGewoneAandelen
    v = [(2, .ruilverhouding), (2, .winstVanaf 5), (2, .winstMate 5), (3, .ruilverhouding), (3, .winstVanaf 3), (3, .winstMate 3)] ∧ (z.aandelenvermeldingen ⟨[], [{ splitsingAandelen 5 .stemrechtloos 10 with van := 2 }]⟩ splitsingGewoneAandelen).contains (1, .gevolgenStemOfWinstrechtloos) = true := by decide +kernel

/-! ## De toelichting op de ruilverhouding (art. 2:334z) -/

attribute [artikel "2:334z"] Titel7Ruilmededeling titel7Ruilmededelingen titel7RuilmededelingenVolledig

/-- Art. 2:334g lid 1, 2:334z en 2:334cc lid 1 onder b: de toelichting van een bestuur is in orde: volledig volgens afdeling 4, met de mededelingen over de ruilverhouding, en bij een verdeling over onderscheiden verkrijgers met de criteria daarvan. -/
@[artikel "2:334g" 1, artikel "2:334z", artikel "2:334cc" 1, artikel "2:334hh" 2]
def Splitsing.toelichtingMetRuil (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) (toelichting : Nat → Fusietoelichting) (criteria : Nat → List String) (p : Fusiepartij) : Bool :=
  let x := toelichting p.nummer
  (!s.afdeling5 c a .toelichting334g || splitsingToelichtingInOrde toelichting p) && (!s.afdeling5 c a .toelichting334z || !s.heeftRuil || titel7RuilmededelingenVolledig x.methoden x.bijzondereMoeilijkheden x.overRuil) && (a.verdeling.isNone || !(criteria p.nummer).isEmpty)

/-- **Wie aandelen ruilt, legt uit hoe hij ze heeft gewaardeerd, net als bij een fusie.** Bij een nieuwe dochter is alleen de gewone toelichting nodig, en krijgt iedereen zijn eigen deel, dan helemaal geen. Krijgt elke broer een eigen bv, dan hoort erbij waarom die verdeling zo is. -/
theorem art2_334z_toelichting : let z : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 .beslotenVennootschap [8, 9] }; let a := splitsingGewoneAandelen; let ok (s : Splitsing) (a : Splitsingsaandelen) (x : Fusietoelichting) (k : List String) := s.toelichtingMetRuil ⟨[], []⟩ a (fun _ => x) (fun _ => k) s.splitser
    let v := { a with verdeling := some [(8, [2]), (9, [3])] }; let t := fusieToelichting
    ok z a t [] = true ∧ t.overRuil.all (fun m => !ok z a { t with overRuil := t.overRuil.filter (· != m) } []) = true ∧ ok z a { t with onderdelen := [] } [] = false ∧ ok z a { t with methoden := ["a", "b"], overRuil := titel7Ruilmededelingen ["a", "b"] false } [] = true ∧
    ok z a { t with methoden := ["a", "b"], overRuil := (titel7Ruilmededelingen ["a", "b"] false).filter (· != .gewicht) } [] = false ∧ ok splitsingUitzakking a fusieGewoneToelichting [] = true ∧ ok splitsingUitzakking a {} [] = false ∧ ok splitsingZuiver a {} [] = true ∧ ok z a fusieGewoneToelichting [] = false ∧
    ok z v t [] = false ∧ ok z v t ["eigen onderneming"] = true := by decide +kernel

/-! ## De accountant (art. 2:334aa) -/

attribute [artikel "2:334aa" 1] Titel7Accountant.aangewezen Titel7Accountant.ruilverklaring
attribute [artikel "2:334aa" 3] Titel7Accountant.verslag
attribute [artikel "2:334aa" 6] Titel7Accountantsstuk.volgt314 Titel7Accountantsstuk.ligt titel7Accountantsstukken

/-- De partijen met aandeelhouders: nv's en bv's, ook een groepsmaatschappij die aandelen toekent. -/
@[artikel "2:334aa" 7, artikel "2:334cc" 2, artikel "2:334ii" 3]
def Splitsing.vennootschappen (s : Splitsing) : List Fusiepartij := s.deelnemers.filter (·.vennootschap)

/-- Art. 2:334aa lid 1, 3 en 7: het onderzoek van de ruilverhouding is nodig, tenzij "de aandeelhouders van elke partij bij de splitsing daarmee instemmen". -/
@[artikel "2:334aa" 1, artikel "2:334aa" 3, artikel "2:334aa" 7]
def Splitsing.ruilonderzoekNodig (s : Splitsing) (instemmers : List Nat) : Bool := s.heeftRuil && !fusieAllenStemmenIn s.vennootschappen instemmers

/-- Art. 2:334cc lid 1 onder c en lid 2: een oordeel over de verdeling is nodig, tenzij al die aandeelhouders ermee instemmen dat het er niet komt. -/
@[artikel "2:334cc" 1, artikel "2:334cc" 2]
def Splitsing.verdelingsoordeelNodig (s : Splitsing) (a : Splitsingsaandelen) (instemmers : List Nat) : Bool := a.verdeling.isSome && !fusieAllenStemmenIn s.vennootschappen instemmers

/-- Art. 2:334aa lid 2: wat de nv houdt met de aandelen die zij krijgt (`vermogen`), was op de dag van haar cijfers genoeg voor het kapitaal, de reserves en "het totaal bedrag van de schadeloosstelling waarop aandeelhouders op grond van artikel 334ee1 recht kunnen doen gelden". -/
@[artikel "2:334aa" 2]
def Splitsing.vermogenGenoeg (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) (vermogen : Option Titel7EigenVermogen) (k : Option Splitsingskapitaal) (cijfers : List Titel7Cijfers) : Bool :=
  k.any fun k => (titel7SchadeloosstellingHoogstens (s.uittreedgroepen c a)).any fun hoogstens => titel7VermogensGenoeg vermogen.toList [s.splitser.nummer] cijfers k.gestortEnOpgevraagd k.reserves hoogstens

/-- Wat iemand van de accountants vraagt en krijgt. -/
@[artikel "2:334aa" 1, artikel "2:334aa" 2, artikel "2:334aa" 4, artikel "2:334cc" 1]
structure Splitsingsonderzoek where
  accountants : List Titel7Accountant
  /-- Het oordeel van de accountant van deze partij of de verdeling van art. 2:334cc redelijk is. `none`: geen oordeel. -/
  verdelingRedelijk : Nat → Option Bool
  /-- De waarde van wat de nv houdt en krijgt (art. 2:334aa lid 2). -/
  vermogen : Option Titel7EigenVermogen
  gedeeld : Option Titel7Gedeeldeaccountant
  /-- Wie ermee instemde dat art. 2:334aa lid 1 en 3 niet gelden, en wie dat voor het oordeel over de verdeling deed. -/
  zonderRuilonderzoek : List Nat
  zonderVerdelingsoordeel : List Nat

/-- Art. 2:334aa lid 1–3 en 7 en 2:334cc lid 1 onder c: voor elke vennootschap die partij is, verklaarde haar accountant wat nodig is: of de ruilverhouding redelijk is, met een verslag over de mededelingen; dat de verdeling redelijk is; en als een nv zich splitst en blijft, dat haar kapitaal gedekt is. -/
@[artikel "2:334aa" 1, artikel "2:334aa" 2, artikel "2:334aa" 3, artikel "2:334aa" 7, artikel "2:334cc" 1, artikel "2:334cc" 2]
def Splitsing.accountantInOrde (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) (o : Splitsingsonderzoek) (k : Option Splitsingskapitaal) (cijfers : List Titel7Cijfers) : Bool :=
  let ruil := s.ruilonderzoekNodig o.zonderRuilonderzoek; let verdeling := s.verdelingsoordeelNodig a o.zonderVerdelingsoordeel
  !s.afdeling5 c a .accountant334aa || s.vennootschappen.all fun p => (!ruil && !verdeling && !s.nvBlijft) || o.accountants.any fun x => x.partij == p.nummer && x.aangewezen && (!ruil || (x.ruilverklaring && x.verslag)) &&
    (!verdeling || o.verdelingRedelijk p.nummer == some true) && (!s.nvBlijft || (x.verklaartDekking && s.vermogenGenoeg c a o.vermogen k cijfers))

/-- Art. 2:334aa lid 4 en 2:334ii lid 3: dezelfde persoon voor twee of meer partijen mag, als hooguit één partij een nv is of de voorzitter van de ondernemingskamer het op verzoek van alle nv's goedkeurde. Een groepsmaatschappij "blijft … buiten beschouwing". -/
@[artikel "2:334aa" 4, artikel "2:334ii" 3]
def Splitsing.accountantsMogen (s : Splitsing) (o : Splitsingsonderzoek) : Bool := titel7ZelfdeAccountantMag (s.partijen.map fun p => (p.nummer, p.vorm)) o.accountants o.gedeeld

/-- Art. 2:334aa lid 5: "De accountants zijn bij alle partijen bij de splitsing gelijkelijk tot onderzoek bevoegd." -/
@[artikel "2:334aa" 5]
def Splitsing.magOnderzoeken (s : Splitsing) (o : Splitsingsonderzoek) (persoon bij : Nat) : Bool := titel7MagOnderzoeken (s.deelnemers.map (·.nummer)) o.accountants persoon bij

/-- Art. 2:334aa lid 6: de stukken die er van de accountants van deze splitsing moeten zijn. `gewijzigd`: opnieuw na een wijziging van het voorstel (art. 2:334h lid 5). -/
@[artikel "2:334aa" 6, artikel "2:334h" 5]
def Splitsing.accountantsstukken (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) (o : Splitsingsonderzoek) (gewijzigd : Bool) : List Titel7Accountantsstuk :=
  if s.afdeling5 c a .accountant334aa then titel7Accountantsstukken (s.vennootschappen.map fun p => (p.nummer, true)) (!s.ruilonderzoekNodig o.zonderRuilonderzoek) (s.nvBlijft || s.verdelingsoordeelNodig a o.zonderVerdelingsoordeel) gewijzigd else []

/-- Voor voorbeelden: deze partijen hebben elk een eigen accountant die de ruilverhouding onderzocht (persoon 71, 72, …), en er is niets bijzonders. -/
def splitsingOnderzoek (partijen : List Nat) : Splitsingsonderzoek := { accountants := partijen.map fun n => fusieAccountant n (70 + n), verdelingRedelijk := fun _ => none, vermogen := none, gedeeld := none, zonderRuilonderzoek := [], zonderVerdelingsoordeel := [] }

/-- **De accountant zegt of de ruil redelijk is, en mag ook nee zeggen; over een verdeling tussen broers moet hij ja zeggen.** Zonder verslag is het niet genoeg, en elke vennootschap heeft er een nodig. Zien alle aandeelhouders van alle partijen ervan af, dan is hij niet nodig; één die dat niet doet, is genoeg om hem nodig te hebben. Van het oordeel over de
verdeling zien zij apart af. -/
theorem art2_334aa_lid1_3_7 : let bv := Rechtsvorm.beslotenVennootschap; let c : Concern := ⟨[], []⟩; let z : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 bv [7, 9] }; let n := splitsingNaarBestaande; let g := splitsingGewoneAandelen; let v := { g with verdeling := some [(7, [2]), (9, [3])] }; let o := splitsingOnderzoek
    let ok (s : Splitsing) (a : Splitsingsaandelen) (o : Splitsingsonderzoek) := s.accountantInOrde c a o none []; let x := fusieAccountant 1 71; let met (x : Titel7Accountant) := { o [] with accountants := [x] }; let oordeel (b : Option Bool) := { o [1] with verdelingRedelijk := fun _ => b }
    ok z g (o [1]) = true ∧ ok z g (o []) = false ∧ ok n g (o [1, 2]) = true ∧ ok n g (o [1]) = false ∧ ok z g (met { x with ruilverhoudingRedelijk := some false }) = true ∧ ok z g (met { x with ruilverhoudingRedelijk := none }) = false ∧ ok z g (met { x with oordeelMededelingen := none }) = false ∧
    ok z g (met { x with doorBestuurAangewezen := false }) = false ∧ ok z g { o [] with zonderRuilonderzoek := [7, 9] } = true ∧ ok z g { o [] with zonderRuilonderzoek := [7] } = false ∧ ok n g { o [] with zonderRuilonderzoek := [9] } = false ∧ ok n g { o [] with zonderRuilonderzoek := [8, 9] } = true ∧
    ok z v (o [1]) = false ∧ ok z v (oordeel (some true)) = true ∧ ok z v (oordeel (some false)) = false ∧ ok z v { o [1] with zonderVerdelingsoordeel := [7, 9] } = true ∧ ok z v { o [1] with zonderVerdelingsoordeel := [7] } = false ∧ ok z v { o [] with zonderRuilonderzoek := [7, 9] } = false ∧
    ok z v { o [] with zonderRuilonderzoek := [7, 9], zonderVerdelingsoordeel := [7, 9] } = true ∧ ok splitsingUitzakking g (o []) = true ∧ ok splitsingZuiver g (o []) = true := by decide +kernel

/-- **Blijft een nv na de splitsing bestaan, dan verklaart de accountant dat zij haar kapitaal nog dekt, ook als alle aandeelhouders van de rest afzien.** Wat zij houdt en krijgt moet op de dag van haar cijfers genoeg zijn: 100 voor 60 aan kapitaal en 40 aan reserve, en geen euro minder. Een bv hoeft dat niet. Bij een fusie gaat deze verklaring over de verkrijger:
daar moet wat binnenkomt de nieuwe aandelen dekken (art. 2:328 lid 1). -/
theorem art2_334aa_lid2_nv : let d := Datum.nr ⟨2026, 3, 31⟩; let s (v : Rechtsvorm) : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 v [9], beschrijving := splitsingPand (some 1) :: splitsingZuiver.beschrijving.drop 1 ++ [splitsingVoorraad (some 2)], verkrijgers := [splitsingBestaand 2 .beslotenVennootschap [8] .aanHouders, splitsingNieuw 3 .beslotenVennootschap .aanHouders] }
    let cijfers := [(splitsingRonde 1 (Datum.nr ⟨2026, 9, 1⟩)).cijfers]; let o (bedrag : Int) (dag : Dag) (dekking : Bool) (af : List Nat) : Splitsingsonderzoek := { splitsingOnderzoek [1, 2] with accountants := (splitsingOnderzoek [1, 2]).accountants.map (fun x => { x with verklaartDekking := dekking }), vermogen := some ⟨1, bedrag, dag, true⟩, zonderRuilonderzoek := af }
    let ok (v : Rechtsvorm) (o : Splitsingsonderzoek) (k : Option Splitsingskapitaal) := (s v).accountantInOrde ⟨[], []⟩ splitsingGewoneAandelen o k cijfers; let nv := Rechtsvorm.naamlozeVennootschap; let k := some (Splitsingskapitaal.mk 60 30 10)
    ok nv (o 100 d true []) k = true ∧ ok nv (o 99 d true []) k = false ∧ ok nv (o 100 (d + 1) true []) k = false ∧ ok nv (o 100 d false []) k = false ∧ ok nv (o 100 d true []) none = false ∧ ok nv (o 100 d false [8, 9]) k = false ∧ ok nv (o 100 d true [8, 9]) k = true ∧ ok nv { o 100 d true [] with vermogen := none } k = false ∧
    ok .beslotenVennootschap (o 0 d false []) none = true ∧ fusieVoorbeeld.dekkingsverklaringNodig .verkrijger = false := by decide +kernel

/-- **De schadeloosstelling in art. 2:334aa lid 2 is altijd nul.** De verklaring is alleen nodig als een nv zich splitst, maar een nv heeft geen stemrechtloze of winstrechtloze aandelen, en alleen daarvoor kan iemand volgens art. 2:334ee1 geld vragen. -/
theorem art2_334aa_lid2_schadeloosstellingNul (s : Splitsing) (c : Concern) (a : Splitsingsaandelen) (h : s.nvBlijft = true) : titel7SchadeloosstellingHoogstens (s.uittreedgroepen c a) = some 0 := by
  have hv : s.splitser.vorm = .naamlozeVennootschap := by simp only [Splitsing.nvBlijft, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
  have : s.uittreedbaar c = [] := by
    simp only [Splitsing.uittreedbaar, Fusie.uittreedbaar, List.filter_eq_nil_iff]
    intro b _
    have : s.uitstapfusie.verdwijnend.any (fun p => p.nummer == b.van && p.vorm == .beslotenVennootschap) = false := by
      rw [List.any_eq_false]; intro p hp
      obtain rfl : p = s.splitser := by simpa [Splitsing.uitstapfusie] using (List.mem_filter.1 hp).1
      simp [hv]
    simp [this]
  simp only [Splitsing.uittreedbaar] at this
  simp [Splitsing.uittreedgroepen, Fusie.uittreedgroepen, this, titel7SchadeloosstellingHoogstens]

/-- **Twee nv's nemen alleen samen één accountant als de ondernemingskamer dat goedvindt.** Een moeder die de aandelen geeft, telt daarvoor niet mee. Elke accountant mag bij elke partij onderzoek doen, ook bij een moeder, en niet bij een nieuwe bv: die is geen partij. De verklaring ligt ook bij het register, het verslag alleen op kantoor; na een
wijziging is alleen de verklaring opnieuw nodig. -/
theorem art2_334aa_lid4_5_6 : let nv := Rechtsvorm.naamlozeVennootschap; let z (v : Splitsingsverkrijger) : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 nv [9], verkrijgers := [v, splitsingNieuw 3 nv .aanHouders] }; let twee := z (splitsingBestaand 2 nv [8] .aanHouders); let moeder := z (splitsingViaMoeder nv)
    let o (ps : List Nat) (g : Option Titel7Gedeeldeaccountant) : Splitsingsonderzoek := { splitsingOnderzoek ps with accountants := ps.map (fusieAccountant · 71), gedeeld := g }; let c : Concern := ⟨[], []⟩; let a := splitsingGewoneAandelen
    twee.accountantsMogen (splitsingOnderzoek [1, 2]) = true ∧ twee.accountantsMogen (o [1, 2] none) = false ∧ twee.accountantsMogen (o [1, 2] (some ⟨[1, 2], some .ondernemingskamer⟩)) = true ∧ twee.accountantsMogen (o [1, 2] (some ⟨[1], some .ondernemingskamer⟩)) = false ∧ moeder.accountantsMogen (o [1, 2, 5] none) = true ∧
    moeder.magOnderzoeken (splitsingOnderzoek [1]) 71 5 = true ∧ moeder.magOnderzoeken (splitsingOnderzoek [1]) 71 2 = true ∧ moeder.magOnderzoeken (splitsingOnderzoek [1]) 71 3 = false ∧ moeder.magOnderzoeken (splitsingOnderzoek [1]) 72 1 = false ∧
    twee.accountantsstukken c a (splitsingOnderzoek []) false = [.verklaring 1, .verslag 1, .verklaring 2, .verslag 2] ∧ twee.accountantsstukken c a (splitsingOnderzoek []) true = [.verklaring 1, .verklaring 2] ∧ twee.accountantsstukken c a { splitsingOnderzoek [] with zonderRuilonderzoek := [8, 9] } false = [] ∧
    splitsingUitzakking.accountantsstukken c a (splitsingOnderzoek []) false = [] := by decide +kernel

/-! ## De inbreng in een nv (art. 2:334bb) -/

/-- Wat er bij één nv die aandelen toekent over de inbreng is. -/
@[artikel "2:334bb" 1, artikel "2:334bb" 2, artikel "2:94a" 1, artikel "2:94b" 1]
structure Splitsingsinbreng where
  /-- De beschrijving met de verklaring van de accountant. `aanAkteGehecht` gaat hier alleen over de beschrijving. -/
  beschrijving : Option Inbrengbeschrijving
  /-- Ook de verklaring is aan de akte van oprichting gehecht. Nodig is dat hier niet (lid 1, tweede zin). -/
  verklaringGehecht : Bool
  /-- Art. 2:94b lid 8: delen van de inbreng bij een bestaande nv, voor als daar effecten bij zitten waarop zij een openbaar bod deed. -/
  delen : List Inbrengdeel
  /-- Art. 2:94a lid 6 en 2:94b lid 6: (allen zien af van de beschrijving, dat besluit is opgegeven, en wat de inbrenger deed). -/
  vrijstelling : Option (Bool × Bool × Inbrenger)
  /-- Art. 2:334bb lid 2: per partij de dag waarop de verklaring bij het register en op kantoor ligt. -/
  neergelegd : List (Nat × Option Dag × Option Dag)
  deriving DecidableEq, Repr

/-- Wat art. 2:94a lid 1 en 2 bij een gewone oprichting vraagt: ook de verklaring van de accountant is "aan de akte van oprichting … gehecht". -/
@[artikel "2:334bb" 1, artikel "2:94a" 2]
def Splitsingsinbreng.zoalsBijOprichting (i : Splitsingsinbreng) (ijkdag : Dag) (stortingsplicht : Nat) : Bool := i.verklaringGehecht && i.beschrijving.any (·.voldoet true ijkdag stortingsplicht)

/-- Art. 2:334bb lid 2 met 2:334h lid 1, 2 en 6: de verklaring over de inbreng ligt op dag `op` bij elke partij, bij het register en (behalve bij een stichting) op kantoor. De aankondiging is die van het voorstel. -/
@[artikel "2:334bb" 2, artikel "2:334h" 1, artikel "2:334h" 2]
def Splitsing.inbrengverklaringLigt (s : Splitsing) (i : Splitsingsinbreng) (op : Dag) : Bool :=
  s.deelnemers.all fun p => i.neergelegd.any fun (n, register, kantoor) => n == p.nummer && register.any (· ≤ op) && (p.vorm == .stichting || kantoor.any (· ≤ op))

/-- Art. 2:334bb lid 1 met 2:94b lid 8: de hele inbreng bij een bestaande nv bestaat uit effecten waarop zij een openbaar bod deed: dan is art. 2:94b niet van toepassing. -/
@[artikel "2:334bb" 1, artikel "2:94b" 8]
def Splitsingsinbreng.alleenOpenbaarBod (i : Splitsingsinbreng) (opgericht : Bool) : Bool := !opgericht && !i.delen.isEmpty && art2_94b_lid8_onderArtikel i.delen == 0

/-- Art. 2:334bb lid 1 en 2: voor de aandelen die deze verkrijger (of zijn groepsmaatschappij) toekent, is de inbreng in orde bij een akte op dag `op`. Alleen bij een nv. Art. 2:94a geldt als zij wordt opgericht, en anders art. 2:94b. Art. 2:94a lid 3 (koers, deskundige of jaarrekening in plaats van een accountant) staat niet in de opsomming, en helpt
dus niet. `toegekend`: nominaal. De groepsmaatschappij en de verkrijger tellen hier als "dezelfde vennootschap" (art. 2:334ii lid 3, laatste zin). -/
@[artikel "2:334bb" 1, artikel "2:334bb" 2, artikel "2:334ii" 3]
def Splitsing.inbrengInOrde (s : Splitsing) (v : Splitsingsverkrijger) (toegekend : Option Nat) (nogTeStorten : Nat) (i : Option Splitsingsinbreng) (op : Dag) : Bool :=
  let nieuw := v.opgericht && v.groep.isNone
  v.toekenner.2 != .naamlozeVennootschap || toegekend == some 0 || toegekend.any fun n => i.any fun i =>
    let vrij := if nieuw then 0 else (i.delen.map (·.waarde)).sum - art2_94b_lid8_onderArtikel i.delen
    i.alleenOpenbaarBod nieuw || (v.alleAandelenNaarSplitser && i.vrijstelling.any fun (af, opgegeven, x) => x.nominaal == n && concernvrijstelling af opgegeven true [x] (titel7VanKracht op)) ||
      (i.beschrijving.any (fun b => b.voldoet nieuw (titel7VanKracht op) (n - nogTeStorten - vrij) && (!nieuw || decide (b.peildag ≤ op))) && s.inbrengverklaringLigt i op)

/-- Voor voorbeelden: een beschrijving van 31 augustus 2026 met een verklaring over `waarde`, die vanaf 1 september 2026 bij deze partijen ligt. -/
def splitsingInbreng (waarde : Nat) (partijen : List Nat) : Splitsingsinbreng :=
  let een := some (Datum.nr ⟨2026, 9, 1⟩); { beschrijving := some { peildag := Datum.nr ⟨2026, 8, 31⟩, verklaring := some (.registeraccountant, waarde) }, verklaringGehecht := false, delen := [], vrijstelling := none, neergelegd := partijen.map (·, een, een) }

/-- **Ook bij een eigen nieuwe nv moet een accountant zeggen dat de inbreng genoeg waard is.** Art. 2:334hh lid 1 maakt daarvoor geen uitzondering. Is hij 1 euro te weinig waard, is de beschrijving meer dan zes maanden oud of hangt zij niet aan de akte, dan kan het niet; dat de verklaring zelf niet aan de akte hangt, mag wel, anders dan bij een gewone
oprichting. Zij moet wel ter inzage liggen. Wordt de dochter een bv, dan is niets van dit alles nodig. -/
theorem art2_334bb_nieuweNv : let op := Datum.nr ⟨2026, 10, 2⟩; let v (r : Rechtsvorm) := splitsingNieuw 2 r (.alleAanSplitser 30 10); let s (r : Rechtsvorm) : Splitsing := { splitsingUitzakking with verkrijgers := [v r] }; let nv := Rechtsvorm.naamlozeVennootschap; let ok (i : Splitsingsinbreng) := (s nv).inbrengInOrde (v nv) (some 100) 0 (some i) op; let i := splitsingInbreng 100 [1]
    let b (f : Inbrengbeschrijving → Inbrengbeschrijving) := ok { i with beschrijving := i.beschrijving.map f }
    (s nv).afdeling5 ⟨[], []⟩ splitsingGewoneAandelen .inbreng334bb = true ∧ ok i = true ∧ i.zoalsBijOprichting (titel7VanKracht op) 100 = false ∧ { i with verklaringGehecht := true }.zoalsBijOprichting (titel7VanKracht op) 100 = true ∧ ok (splitsingInbreng 99 [1]) = false ∧ (s nv).inbrengInOrde (v nv) (some 100) 1 (some (splitsingInbreng 99 [1])) op = true ∧ ok (splitsingInbreng 100 []) = false ∧ b ({ · with peildag := Datum.nr ⟨2026, 4, 3⟩ }) = true ∧ b ({ · with peildag := Datum.nr ⟨2026, 4, 2⟩ }) = false ∧
    b ({ · with peildag := op }) = true ∧ b ({ · with peildag := op + 1 }) = false ∧ b ({ · with aanAkteGehecht := false }) = false ∧ b ({ · with doorAllenOndertekend := false }) = false ∧ b ({ · with dalingBekend := true }) = false ∧ b ({ · with dalingBekend := true, tweedeVerklaring := some (.registeraccountant, 100) }) = true ∧
    ok { i with neergelegd := [(1, some op, none)] } = false ∧ ok { i with neergelegd := [(1, none, some op)] } = false ∧ ok { i with neergelegd := [(1, some op, some (op + 1))] } = false ∧ (s nv).inbrengInOrde (v nv) (some 100) 0 none op = false ∧ (s nv).inbrengInOrde (v nv) none 0 (some i) op = false ∧
    (s .beslotenVennootschap).inbrengInOrde (v .beslotenVennootschap) none 0 none op = true := by decide +kernel

/-- **Een moeder die voor haar nieuwe nv instaat, heeft ook bij een splitsing geen accountant nodig** (art. 2:94a lid 6). Zij mag haar aandelen dan pas verkopen als een jaar na het deponeren voorbij is (lid 7), en schulden aan derden moet zij zo nodig betalen (lid 6 onder d); voor een bewind daarover kan ook een schuldeiser naar de kantonrechter (lid 8). Krijgen haar
aandeelhouders de aandelen, dan kan het niet. Staat zij voor te weinig in, dan ook niet. -/
theorem art2_334bb_lid1_moeder : let op := Datum.nr ⟨2026, 10, 2⟩; let nv := Rechtsvorm.naamlozeVennootschap; let m (n : Nat) : Inbrenger := { nominaal := n, nietUitkeerbareReserves := n, toegezegd := n, gedeponeerdeBalans := some (Datum.nr ⟨2025, 12, 31⟩), afgezonderd := n }; let g := Datum.nr ⟨2027, 6, 1⟩
    let ok (t : Splitsingstoekenning) (x : Bool × Bool × Inbrenger) := splitsingUitzakking.inbrengInOrde (splitsingNieuw 2 nv t) (some 100) 0 (some { beschrijving := none, verklaringGehecht := false, delen := [], vrijstelling := some x, neergelegd := [] }) op
    ok (.alleAanSplitser 30 10) (true, true, m 100) = true ∧ ok .aanHouders (true, true, m 100) = false ∧ ok (.alleAanSplitser 30 10) (true, true, m 99) = false ∧ ok (.alleAanSplitser 30 10) (false, true, m 100) = false ∧ ok (.alleAanSplitser 30 10) (true, false, m 100) = false ∧
    ok (.alleAanSplitser 30 10) (true, true, { m 100 with gedeponeerdeBalans := some (Datum.nr ⟨2025, 4, 3⟩) }) = false ∧ art2_94a_lid7_magVervreemden (some g) (Datum.nr ⟨2028, 6, 1⟩) = false ∧ art2_94a_lid7_magVervreemden (some g) (Datum.nr ⟨2028, 6, 2⟩) = true ∧
    ({ ontstaan := titel7VanKracht op, opgegeven := some g } : Concernvordering).gedekt (titel7VanKracht op) (some g) = true ∧ (Concernbewind.instellen true).mogelijk = true := by decide +kernel

/-- Art. 2:334bb lid 1 met 2:94b lid 7: een bestaande nv die aandelen toekent, legt de verklaring "binnen acht dagen na de dag waarop de aandelen zijn genomen" ook bij het handelsregister neer, met de namen van de inbrengers en het gestorte bedrag. De aandelen zijn genomen als de splitsing van kracht wordt. -/
@[artikel "2:334bb" 1, artikel "2:94b" 7]
def Splitsingsverkrijger.inbrengNagemeld (v : Splitsingsverkrijger) (akteOp : Dag) (metNamenEnBedrag : Bool) (neergelegd : Option Dag) : Bool := v.toekenner.2 != .naamlozeVennootschap || (v.opgericht && v.groep.isNone) || art2_94b_lid7_opTijd (titel7VanKracht akteOp) metNamenEnBedrag neergelegd

/-- **Een bestaande nv hoeft niets aan een akte te hechten, maar meldt de inbreng binnen acht dagen.** Mist de handtekening van een bestuurder met opgave van reden, dan is dat genoeg. Zitten er aandelen bij waarop zij een openbaar bod deed, dan telt alleen de rest. Geeft de moeder-nv van een nieuwe bv de aandelen, dan geldt dat ook voor haar. -/
theorem art2_334bb_bestaandeNv : let op := Datum.nr ⟨2026, 10, 2⟩; let nv := Rechtsvorm.naamlozeVennootschap; let v := splitsingBestaand 2 nv [8] .aanHouders; let moeder := splitsingNieuw 2 .beslotenVennootschap (.doorGroepsmaatschappij (fusiePartij 5 nv [4])); let s : Splitsing := { splitsingZuiver with verkrijgers := [v, splitsingNieuw 3 .beslotenVennootschap .aanHouders] }
    let los (i : Splitsingsinbreng) := { i with beschrijving := i.beschrijving.map ({ · with aanAkteGehecht := false, doorAllenOndertekend := false, redenGemeld := true }) }; let ok (i : Splitsingsinbreng) := s.inbrengInOrde v (some 100) 0 (some i) op; let bod (b : Bool) : Inbrengdeel := ⟨40, true, b, .gereglementeerdeMarkt⟩
    let d := titel7VanKracht op
    ok (los (splitsingInbreng 100 [1, 2])) = true ∧ ok (los (splitsingInbreng 100 [1])) = false ∧ ok (los (splitsingInbreng 99 [1, 2])) = false ∧ ok { los (splitsingInbreng 60 [1, 2]) with delen := [bod true] } = true ∧ ok { los (splitsingInbreng 60 [1, 2]) with delen := [bod false] } = false ∧
    ok { splitsingInbreng 0 [] with beschrijving := none, delen := [bod true] } = true ∧ ok { splitsingInbreng 0 [] with beschrijving := none, delen := [bod true, { waarde := 1 }] } = false ∧
    v.inbrengNagemeld op true (some (d + 9)) = true ∧ v.inbrengNagemeld op true (some (d + 10)) = false ∧ v.inbrengNagemeld op false (some d) = false ∧ (splitsingNieuw 2 nv .aanHouders).inbrengNagemeld op true none = true ∧ moeder.inbrengNagemeld op true none = false ∧
    ({ s with verkrijgers := [moeder, splitsingNieuw 3 .beslotenVennootschap .aanHouders] } : Splitsing).inbrengInOrde moeder (some 100) 0 (some (los (splitsingInbreng 100 [1, 5]))) op = true := by decide +kernel

/-- Art. 2:334ii lid 3, laatste zin, met 2:204b: bij een bv die aandelen toekent, telt een beschrijving van de inbreng (`InbrengbeschrijvingBv.voldoet`) alsof zij het vermogen zelf kreeg, ook als het naar haar dochter gaat. Deze afdeling eist die beschrijving niet (kop). -/
@[artikel "2:334ii" 3, artikel "2:204b" 1]
def Splitsing.inbrengBijBv (v : Splitsingsverkrijger) (i : InbrengbeschrijvingBv) (akteOp : Dag) : Option Bool := if v.toekenner.2 == .beslotenVennootschap then some (i.voldoet (v.opgericht && v.groep.isNone) (titel7VanKracht akteOp)) else none

/-- **Krijgt de dochter het vermogen en geeft de moeder de aandelen, dan is dat voor de inbrengregels één vennootschap.** De moeder-bv bestond al, dus mag een bestuurder met opgave van reden ontbreken, ook als haar dochter nieuw is; bij een nieuwe bv die zelf de aandelen geeft, tekenen alle oprichters. -/
theorem art2_334ii_lid3_inbreng : let op := Datum.nr ⟨2026, 10, 2⟩; let bv := Rechtsvorm.beslotenVennootschap; let i : InbrengbeschrijvingBv := { peildag := Datum.nr ⟨2026, 4, 3⟩, doorAllenOndertekend := false, redenGemeld := true }; let via (v : Rechtsvorm) := splitsingNieuw 2 bv (.doorGroepsmaatschappij (fusiePartij 5 v [4]))
    Splitsing.inbrengBijBv (via bv) i op = some true ∧ Splitsing.inbrengBijBv (splitsingNieuw 2 bv .aanHouders) i op = some false ∧ Splitsing.inbrengBijBv (via bv) { i with peildag := Datum.nr ⟨2026, 4, 2⟩ } op = some false ∧ Splitsing.inbrengBijBv (via .naamlozeVennootschap) i op = none := by decide +kernel

/-! ## Ieder zijn eigen bv (art. 2:334cc) -/

/-- Art. 2:334cc lid 1, eerste zin: de akte kan "onderscheiden aandeelhouders" aandeelhouder maken van "onderscheiden verkrijgende rechtspersonen": alleen bij een zuivere splitsing van een nv of bv in nv's of bv's die aandelen toekennen. Iedere aandeelhouder krijgt ergens aandelen, bij iedere verkrijger krijgt iemand ze, en er staat niemand anders in. -/
@[artikel "2:334cc" 1]
def Splitsing.verdelingMag (s : Splitsing) (a : Splitsingsaandelen) : Bool := a.verdeling.all fun d =>
  s.soort == some .zuiver && s.splitser.vennootschap && s.verkrijgers.all (fun v => titel7NvOfBv v.vorm && v.kentToeAanHouders) && !s.splitser.houders.isEmpty && decide (d.map (·.1)).Nodup &&
    s.splitser.houders.all (fun h => h == s.splitser.nummer || d.any fun (wie, bij) => wie == h && !bij.isEmpty) && d.all (fun (wie, bij) => s.splitser.houders.contains wie && bij.all s.ontvangers.contains) && s.ontvangers.all fun n => d.any (·.2.contains n)

/-- Art. 2:334cc lid 1 onder a: het voorstel zegt van iedere aandeelhouder van welke verkrijgers hij aandeelhouder wordt, en zegt niets anders dan de akte. -/
@[artikel "2:334cc" 1]
def Splitsingsaandelen.verdelingVermeld (a : Splitsingsaandelen) (inVoorstel : List (Nat × List Nat)) : Bool := a.verdeling.all fun d => d.all inVoorstel.contains && inVoorstel.all d.contains

/-- Art. 2:334cc lid 1 onder d: "een meerderheid van drie vierden van de uitgebrachte stemmen in een vergadering waarin 95% van het geplaatste kapitaal is vertegenwoordigd". -/
@[artikel "2:334cc" 1]
def splitsingVerdelingsmeerderheid (s : Stemming) : Bool := decide (0 < s.uitgebracht ∧ 3 * s.uitgebracht ≤ 4 * s.voor ∧ 95 * s.geplaatst ≤ 100 * s.vertegenwoordigd)

/-- **Wie twee broers elk een eigen bv geeft, heeft drie vierden van de stemmen nodig, en bijna iedereen in de zaal.** Precies drie vierden en precies 95 procent is genoeg, iets minder niet. Wie deze meerderheid haalt, haalt ook de gewone van art. 2:334ee lid 1. -/
theorem art2_334cc_lid1_d_meerderheid : let m (voor uit er : Nat) := splitsingVerdelingsmeerderheid { voor, uitgebracht := uit, vertegenwoordigd := er, geplaatst := 100 }
    m 75 100 95 = true ∧ m 74 100 95 = false ∧ m 75 100 94 = false ∧ m 0 0 100 = false ∧ ∀ s : Stemming, splitsingVerdelingsmeerderheid s = true → s.volstrekt = true ∧ titel7TweeDerdenBijLageOpkomst s = true := by
  refine ⟨by decide, by decide, by decide, by decide, fun s h => ?_⟩
  simp only [splitsingVerdelingsmeerderheid, decide_eq_true_eq] at h
  simp only [Stemming.volstrekt, titel7TweeDerdenBijLageOpkomst, Stemming.tweeDerden, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- **Broer 8 krijgt bv 2 en broer 9 bv 3.** Dat kan niet als de oude bv blijft bestaan, als een van hen niets krijgt, als een bv zonder aandeelhouder blijft of als een buitenstaander meedeelt. Het voorstel moet het precies zo zeggen. Daarna is ieder alleen aandeelhouder van zijn eigen bv; zonder verdeling van allebei. -/
theorem art2_334cc_lid1_broers : let bv := Rechtsvorm.beslotenVennootschap; let z : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 bv [8, 9] }; let a (d : Option (List (Nat × List Nat))) : Splitsingsaandelen := { splitsingGewoneAandelen with verdeling := d }; let d := [(8, [2]), (9, [3])]; let c : Concern := ⟨[], []⟩
    let mag (d : List (Nat × List Nat)) := z.verdelingMag (a (some d)); let krijgt (x : Option (List (Nat × List Nat))) := let bs := z.belangenUit c (a x) (fun _ => 0); bs.map fun b => (b.houder, z.nieuweBelangen bs b)
    mag d = true ∧ mag [(8, [2])] = false ∧ mag [(8, [2, 3]), (9, [])] = false ∧ mag [(8, [2]), (9, [2])] = false ∧ mag ((7, [2]) :: d) = false ∧ mag [(8, [2, 4]), (9, [3])] = false ∧ mag ((8, [3]) :: d) = false ∧ ({ z with beschrijving := splitsingLening (some 1) :: z.beschrijving } : Splitsing).verdelingMag (a (some d)) = false ∧
    ({ z with splitser := fusiePartij 1 bv [] } : Splitsing).verdelingMag (a (some d)) = false ∧ ({ z with splitser := fusiePartij 1 bv [1, 8, 9] } : Splitsing).verdelingMag (a (some d)) = true ∧ z.verdelingMag (a none) = true ∧
    (a (some d)).verdelingVermeld d = true ∧ (a (some d)).verdelingVermeld [(8, [2])] = false ∧ (a (some d)).verdelingVermeld ((9, [2]) :: d) = false ∧ krijgt (some d) = [(8, [2]), (9, [3])] ∧ krijgt none = [(8, [2, 3]), (9, [2, 3])] := by decide +kernel

/-! ## Wie nog meer de stukken mag zien (art. 2:334dd) -/

attribute [artikel "2:334dd"] Titel7Meekijker Titel7Meekijker.alsInzager titel7Inzagekring

/-- Art. 2:334h lid 2 en 2:334dd: deze certificaathouder of vergadergerechtigde, die bij partij `eigen` hoort, kan de stukken op dag `op` inzien op het adres van rechtspersoon `bij`. -/
@[artikel "2:334dd", artikel "2:334h" 2]
def Splitsing.inzageMeekijker (s : Splitsing) (eigen : Fusiepartij) (bij : Nat) (m : Titel7Meekijker) (neergelegd : Dag) (akteOp : Option Dag) (op : Dag) : Bool :=
  s.deelnemers.contains eigen && s.inzage bij eigen.nummer (m.alsInzager eigen.vorm) (titel7Inzagekring (art2_334v_geldt s)) neergelegd akteOp op

/-- **Wie een certificaat heeft, mag de stukken zien als een aandeelhouder, net als bij een fusie.** In een bv moet hij vergaderrecht hebben, in een nv moeten de certificaten met haar medewerking zijn uitgegeven. Na de splitsing kan hij bij elke nieuwe bv terecht, tot en met 31 december. Geeft een moeder de aandelen, dan liggen de stukken ook bij haar. -/
theorem art2_334dd_certificaathouder : let n := Datum.nr ⟨2026, 4, 1⟩; let akte := some (Datum.nr ⟨2026, 6, 30⟩); let z (v : Rechtsvorm) : Splitsing := { splitsingZuiver with splitser := fusiePartij 1 v [9] }; let bv := Rechtsvorm.beslotenVennootschap; let nv := Rechtsvorm.naamlozeVennootschap
    let mag (v : Rechtsvorm) (bij : Nat) (k : Titel7Meekijker) := (z v).inzageMeekijker (z v).splitser bij k n akte; let juli := Datum.nr ⟨2026, 7, 1⟩; let moeder : Splitsing := { z bv with verkrijgers := [splitsingViaMoeder nv, splitsingNieuw 3 bv .aanHouders] }
    mag bv 1 (.inBv (.certificaathouder true)) n = true ∧ mag bv 1 (.inBv (.certificaathouder false)) n = false ∧ mag nv 1 (.certificaathouderNv true) n = true ∧ mag nv 1 (.certificaathouderNv false) n = false ∧ mag bv 1 (.certificaathouderNv true) n = false ∧
    [2, 3].all (fun bij => mag bv bij (.inBv (.certificaathouder true)) (Datum.nr ⟨2026, 12, 31⟩) && !mag bv bij (.inBv (.certificaathouder true)) (Datum.nr ⟨2027, 1, 1⟩)) = true ∧ (z bv).inzageMeekijker (fusiePartij 7 bv [9]) 1 (.inBv (.certificaathouder true)) n akte n = false ∧
    moeder.inzageMeekijker (fusiePartij 5 nv [4]) 5 (.certificaathouderNv true) n akte n = true ∧ moeder.inzageMeekijker moeder.splitser 5 (.inBv (.certificaathouder true)) n akte juli = true ∧ moeder.inzageMeekijker moeder.splitser 5 (.inBv (.certificaathouder true)) n akte (juli - 1) = false := by decide +kernel

/-! ## De groepsmaatschappij moet echt bij de verkrijger horen (art. 2:334ii lid 2) -/

/-- Art. 2:334ii lid 2, eerste zin: "de groepsmaatschappij alleen of samen met een andere groepsmaatschappij" verschaft "het gehele geplaatste kapitaal van de verkrijgende vennootschap". Eigen aandelen tellen niet mee, statutair stemloze wel (art. 2:24d). Bij een nieuwe vennootschap zegt het `Concern` wie haar aandelen neemt. -/
@[artikel "2:334ii" 2, artikel "2:24b", artikel "2:24d" 1, artikel "2:24d" 2]
def Splitsing.groepVerschaftAlles (s : Splitsing) (c : Concern) (groepVan : Nat → Option Nat) (v moeder : Nat) : Bool :=
  let k := s.concern c; let wie := (k.belangen.filter fun b => b.van == v && (k.stemrechtVoorTelling b).teltMee "334ii lid 2").map fun b => b.houding.kapitaalBij b.houder
  let inGroep (n : Nat) := n != v && art2_24b_groepsmaatschappijen (groepVan n) (groepVan v)
  inGroep moeder && wie.contains moeder && wie.any fun ander => inGroep ander && wie.all fun n => n == moeder || n == ander

/-- Art. 2:334ii lid 1 en 2: elke groepsmaatschappij die aandelen toekent, mag dat. Over één rechtspersoon staan nergens twee verschillende opgaven. -/
@[artikel "2:334ii" 1, artikel "2:334ii" 2]
def Splitsing.groepenMogen (s : Splitsing) (c : Concern) (groepVan : Nat → Option Nat) : Bool :=
  s.verkrijgers.all fun v => v.groep.all fun g => s.groepVerschaftAlles c groepVan v.nummer g.nummer && s.deelnemers.all fun p => p.nummer != g.nummer || p == g

/-- **Een moeder geeft alleen haar eigen aandelen als zij, zo nodig met één zuster, alles in de verkrijger heeft**, net als bij een fusie (art. 2:333a lid 2). Een stemloos aandeel van een buitenstaander staat in de weg, een eigen aandeel van de verkrijger niet. Horen zij niet bij één groep, of zijn er drie, dan kan het niet. Ook een nieuwe dochter kan het
vermogen krijgen, als bekend is dat haar moeder alle aandelen neemt. Is de moeder zelf ook verkrijger, dan moet over haar overal hetzelfde zijn opgegeven. -/
theorem art2_334ii_lid2_moeder : let bv := Rechtsvorm.beslotenVennootschap; let v (h : List Nat) := splitsingBestaand 2 bv h (.doorGroepsmaatschappij (fusiePartij 5 bv [4])); let s (k : Splitsingsverkrijger) : Splitsing := { splitsingZuiver with verkrijgers := [k, splitsingNieuw 3 bv .aanHouders] }; let g (n : Nat) := if n ≤ 7 then some 1 else none
    let nieuw := splitsingNieuw 2 bv (.doorGroepsmaatschappij (fusiePartij 5 bv [4])); let leeg : Concern := ⟨[], []⟩; let mag (h : List Nat) := (s (v h)).groepenMogen leeg g; let f (h : List Nat) : Fusie := { partijen := [fusiePartij 2 bv h, fusiePartij 1 bv [9]], verkrijger := .partij 2 }
    mag [5] = true ∧ mag [5, 6] = true ∧ mag [5, 6, 7] = false ∧ mag [5, 8] = false ∧ mag [6] = false ∧ mag [5, 2] = true ∧ (s (v [5])).groepenMogen leeg (fun _ => none) = false ∧ (s (v [5, 8])).groepenMogen ⟨[], [{ houder := 8, van := 2, stemrecht := .statutairStemloosBv }]⟩ g = false ∧
    (let ook (h : List Nat) : Splitsing := { splitsingZuiver with verkrijgers := [v [5], splitsingBestaand 5 bv h .aanHouders] }; (ook [4]).groepenMogen leeg g = true ∧ (ook [7]).groepenMogen leeg g = false) ∧
    (s nieuw).groepenMogen leeg g = false ∧ (s nieuw).groepenMogen ⟨[], [{ houder := 5, van := 2 }]⟩ g = true ∧ splitsingZuiver.groepenMogen leeg g = true ∧
    [[5], [5, 6], [5, 6, 7], [5, 8], [6], [5, 2]].all (fun h => (f h).groepVerschaftAlles (fusieMoeder bv) leeg g 5 == mag h) = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
