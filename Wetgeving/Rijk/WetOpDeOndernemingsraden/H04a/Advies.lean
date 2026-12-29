import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04.Overleg

/-!
# Wet op de ondernemingsraden, art. 25, 26 en 30: het adviesrecht

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>

De ondernemer moet advies vragen, maar hoeft het niet te volgen. Volgt hij het niet, dan wacht hij een maand en kan de raad naar de ondernemingskamer.
-/

namespace Wetgeving.WetOpDeOndernemingsraden

/-! ## Waarover advies (art. 25 lid 1) -/

/-- De adviesplichtige besluiten (art. 25 lid 1). `belangrijk` is een oordeel; het staat alleen waar de wet dat woord gebruikt. -/
@[artikel "25" 1]
inductive Adviesonderwerp where
  /-- a: overdracht van de zeggenschap over (een onderdeel van) de onderneming. -/
  | overdrachtZeggenschap
  /-- b: vestigen, overnemen of afstoten van een andere onderneming. -/
  | andereOnderneming
  /-- b: duurzame samenwerking aangaan, belangrijk wijzigen of verbreken. `wijziging`: het gaat om een wijziging. -/
  | samenwerking (wijziging belangrijk : Bool)
  /-- c: beëindiging van de werkzaamheden. `onderdeel`: alleen van een onderdeel. -/
  | beeindiging (onderdeel belangrijk : Bool)
  /-- d: inkrimping, uitbreiding of andere wijziging van de werkzaamheden. -/
  | wijzigingWerkzaamheden (belangrijk : Bool)
  /-- e: wijziging in de organisatie of in de verdeling van bevoegdheden. -/
  | organisatie (belangrijk : Bool)
  /-- f: verhuizing. -/
  | verplaatsing
  /-- g: groepsgewijs werven of inlenen. -/
  | groepsgewijsWerven
  /-- h -/
  | investering (belangrijk : Bool)
  /-- i: krediet aantrekken. -/
  | kredietAantrekken (belangrijk : Bool)
  /-- j: krediet verstrekken of zekerheid stellen voor een andere ondernemer. `normaal`: in de normale uitoefening van werkzaamheden. -/
  | kredietVerstrekken (belangrijk normaal : Bool)
  /-- k -/
  | technologie (belangrijk : Bool)
  /-- l -/
  | milieumaatregel (belangrijk : Bool)
  /-- m: zelf het risico van ziekengeld of WGA-uitkeringen dragen. -/
  | eigenRisico
  /-- n: een adviesopdracht aan een deskundige van buiten over een van deze onderwerpen. `overAndereOnderneming`: over een onderwerp van b. -/
  | adviesopdracht (overAndereOnderneming : Bool)
  deriving DecidableEq, Repr

vereist WetFinancieringSocialeVerzekeringen art "40" lid 1 voor Adviesonderwerp omdat "art. 25 lid 1 onder m: zelf het risico dragen"

/-- Het buitenland (art. 25 lid 1, slot). -/
@[artikel "25" 1]
structure Buitenland where
  /-- De andere onderneming is of wordt in het buitenland gevestigd. -/
  gevestigdInBuitenland : Bool := false
  /-- Redelijkerwijs te verwachten is een besluit als bedoeld onder c–f voor een onderneming van de ondernemer in Nederland. -/
  gevolgInNederland : Bool := false
  deriving DecidableEq, Repr

/-- Onder b, of onder n over een onderwerp van b: daar geldt de buitenlanduitzondering. -/
@[artikel "25" 1]
def Adviesonderwerp.onderB : Adviesonderwerp → Bool
  | .andereOnderneming | .samenwerking .. | .adviesopdracht true => true
  | _ => false

/-- Art. 25 lid 1: moet de ondernemer advies vragen? -/
@[artikel "25" 1]
def Adviesonderwerp.adviesplichtig (o : Adviesonderwerp) (b : Buitenland := {}) : Bool :=
  !(o.onderB && b.gevestigdInBuitenland && !b.gevolgInNederland) && match o with
    | .samenwerking wijziging belangrijk | .beeindiging wijziging belangrijk => !wijziging || belangrijk
    | .wijzigingWerkzaamheden x | .organisatie x | .investering x | .kredietAantrekken x | .technologie x | .milieumaatregel x => x
    | .kredietVerstrekken belangrijk normaal => belangrijk && !normaal
    | _ => true

/-- **Een buitenlandse overname gaat buiten de raad om, tenzij Nederland het merkt.** Leidt zij hier tot sluiting, krimp, reorganisatie of verhuizing, dan moet
er wel advies worden gevraagd. -/
theorem overname_buitenland (g : Bool) : Adviesonderwerp.andereOnderneming.adviesplichtig ⟨true, g⟩ = g ∧
    (Adviesonderwerp.adviesopdracht true).adviesplichtig ⟨true, g⟩ = g := by cases g <;> decide

/-- **De hele zaak sluiten is altijd adviesplichtig**, een onderdeel alleen als het belangrijk is. Een verhuizing is dat ook altijd, hoe klein ook, en het
buitenland maakt voor beide niet uit. -/
theorem sluiting_altijd (b : Buitenland) (x : Bool) : (Adviesonderwerp.beeindiging false x).adviesplichtig b = true ∧
    (Adviesonderwerp.beeindiging true x).adviesplichtig b = x ∧ Adviesonderwerp.verplaatsing.adviesplichtig b = true := by
  cases x <;> exact ⟨rfl, rfl, rfl⟩

/-- Een bank die een klant leent, hoeft haar raad daar niet over te horen. -/
theorem krediet_normaal (x : Bool) (b : Buitenland) : (Adviesonderwerp.kredietVerstrekken x true).adviesplichtig b = false := by cases x <;> rfl

/-! ## Hoe advies wordt gevraagd (art. 25 lid 2–4) -/

/-- De adviesaanvraag en wat daarop volgde (art. 25 lid 2–4). -/
@[artikel "25" 2, artikel "25" 3, artikel "25" 4]
structure Adviesaanvraag where
  schriftelijk : Bool
  /-- Lid 2: het advies kan nog van wezenlijke invloed zijn (oordeel). -/
  opTijd : Bool
  /-- Lid 3. -/
  beweegredenen : Bool
  gevolgenPersoneel : Bool
  voorgenomenMaatregelen : Bool
  /-- Lid 4: hoe vaak er in een overlegvergadering over is gepraat. -/
  overlegmomenten : Nat
  deriving DecidableEq, Repr

/-- Art. 25 lid 2 en 3: de aanvraag is in orde. -/
@[artikel "25" 2, artikel "25" 3]
def Adviesaanvraag.volledig (a : Adviesaanvraag) : Bool :=
  a.schriftelijk && a.opTijd && a.beweegredenen && a.gevolgenPersoneel && a.voorgenomenMaatregelen

/-- Art. 25 lid 2–4: de raad is echt in de gelegenheid gesteld te adviseren: een goede aanvraag en minstens één overleg. -/
@[artikel "25" 2, artikel "25" 3, artikel "25" 4]
def Adviesaanvraag.gelegenheid (a : Adviesaanvraag) : Bool := a.volledig && decide (1 ≤ a.overlegmomenten)

/-- **Advies vragen over een genomen besluit is geen advies vragen.** -/
theorem advies_teLaat (a : Adviesaanvraag) (h : a.opTijd = false) : a.gelegenheid = false := by simp [Adviesaanvraag.gelegenheid, Adviesaanvraag.volledig, h]

/-- Art. 25 lid 4, tweede volzin: wie erbij moet zijn als over de adviesaanvraag wordt overlegd. Dat is art. 24 lid 2, zonder de vrijstelling van lid 3 voor wie vijf
ondernemingsraden heeft. Via art. 30 lid 3 geldt het ook bij een bestuurder. -/
@[artikel "25" 4, artikel "30" 3]
def art25_lid4_aanwezig (o : Ondernemer) (raadZietAf : Bool) : Option VerplichteAanwezige := { o with raden := 1 }.aanwezig raadZietAf

/-- **Een groot concern hoeft zijn commissarissen niet naar de halfjaarlijkse bespreking te sturen, maar wel naar het overleg over een reorganisatie.** Art. 25 lid 4 neemt de
vrijstelling voor vijf ondernemingsraden niet over; bij een kleiner concern maakt het niets uit. -/
theorem advies_concernNietVrij (o : Ondernemer) (z : Bool) :
    (5 ≤ o.raden → o.aanwezig z = none) ∧ (o.raden < 5 → art25_lid4_aanwezig o z = o.aanwezig z) ∧
    art25_lid4_aanwezig ⟨.naamlozeVennootschap, true, 0, 5⟩ false = some .commissarissen ∧ art25_lid4_aanwezig o true = none := by
  refine ⟨fun h => vijfRaden o h z, fun h => ?_, by decide, by simp [art25_lid4_aanwezig, Ondernemer.aanwezig]⟩
  simp [art25_lid4_aanwezig, Ondernemer.aanwezig, Nat.not_le.2 h]

/-! ## Het besluit en de wachttijd (art. 25 lid 5 en 6) -/

/-- Een besluit na advies (art. 25 lid 5 en 6). -/
@[artikel "25" 5, artikel "25" 6]
structure BesluitNaAdvies where
  /-- Het besluit stemt helemaal overeen met het advies. -/
  volgtAdvies : Bool
  /-- De dag waarop de raad schriftelijk in kennis is gesteld. -/
  kennisgeving : Dag
  /-- Lid 5: uitgelegd waarom van het advies is afgeweken. -/
  afwijkingGemotiveerd : Bool := false
  /-- Lid 6: de raad geeft te kennen dat wachten niet hoeft. -/
  raadZietAf : Bool := false
  deriving DecidableEq, Repr

/-- Art. 25 lid 5: de mededeling is in orde; een afwijking wordt uitgelegd. -/
@[artikel "25" 5]
def BesluitNaAdvies.mededelingInOrde (b : BesluitNaAdvies) : Bool := b.volgtAdvies || b.afwijkingGemotiveerd

/-- Art. 25 lid 6 en 26 lid 2: de laatste dag van de maand die begint na de dag van de kennisgeving. Leeskeuze: de Algemene termijnenwet geldt voor beide
termijnen, zodat zij op dezelfde dag eindigen. Zou zij alleen voor het beroep gelden, dan kon de ondernemer in een weekend al beginnen terwijl het beroep nog
openstaat. -/
@[artikel "25" 6, artikel "26" 2]
def BesluitNaAdvies.eindeMaand (b : BesluitNaAdvies) : Option Dag := AlgemeneTermijnenwet.einddag b.kennisgeving (.maanden 1)

/-- Art. 25 lid 6: mag de ondernemer het besluit op deze dag uitvoeren? -/
@[artikel "25" 6]
def BesluitNaAdvies.magUitvoeren (b : BesluitNaAdvies) (d : Dag) : Bool := b.volgtAdvies || b.raadZietAf || b.eindeMaand.all (decide <| · < d)

/-! ## Beroep bij de ondernemingskamer (art. 26) -/

/-- Waarom de raad in beroep gaat (art. 26 lid 1). -/
@[artikel "26" 1]
inductive Beroepsreden where
  /-- Het besluit wijkt af van het advies. -/
  | wijktAf
  /-- Er zijn feiten bekend geworden waarmee het advies anders had kunnen zijn. -/
  | nieuweFeiten
  deriving DecidableEq, Repr

/-- Art. 26 lid 1: staat beroep open op deze grond? -/
@[artikel "26" 1]
def Beroepsreden.geldt (nieuweFeitenBekend : Bool) (b : BesluitNaAdvies) : Beroepsreden → Bool
  | .wijktAf => !b.volgtAdvies
  | .nieuweFeiten => nieuweFeitenBekend

/-- Art. 26 lid 1 en 2: de raad kan op deze dag beroep instellen. -/
@[artikel "26" 1, artikel "26" 2]
def art26_beroepOpen (b : BesluitNaAdvies) (nieuweFeitenBekend : Bool) (d : Dag) : Bool :=
  [Beroepsreden.wijktAf, .nieuweFeiten].any (·.geldt nieuweFeitenBekend b) && decide (b.kennisgeving ≤ d) && b.eindeMaand.any (decide <| d ≤ ·)

/-- **Zolang de raad in beroep kan omdat zijn advies niet is gevolgd, mag de ondernemer niet beginnen**, tenzij de raad zelf zegt dat het mag. De twee
termijnen van een maand sluiten op elkaar aan. -/
theorem beroepstermijn_wachttijd (b : BesluitNaAdvies) (d : Dag) (hv : b.volgtAdvies = false) (hz : b.raadZietAf = false) (n : Bool)
    (h : art26_beroepOpen b n d = true) : b.magUitvoeren d = false := by
  simp only [art26_beroepOpen, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  simp only [BesluitNaAdvies.magUitvoeren, hv, hz, Bool.false_or]
  cases he : b.eindeMaand with
  | none => simp [he] at h
  | some e =>
    simp only [he, Option.any_some, decide_eq_true_eq, Option.all_some, decide_eq_false_iff_not] at h ⊢
    exact Nat.not_lt.2 h

/-- **Komen er later nieuwe feiten boven, dan loopt de ondernemer vooruit.** Een besluit dat het advies volgt, mag meteen worden uitgevoerd, ook al kan de
raad er nog een maand tegen in beroep. -/
theorem nieuweFeiten_geenWachttijd : let b : BesluitNaAdvies := ⟨true, Datum.nr ⟨2026, 3, 2⟩, false, false⟩
    b.magUitvoeren (Datum.nr ⟨2026, 3, 2⟩) = true ∧ art26_beroepOpen b true (Datum.nr ⟨2026, 4, 2⟩) = true ∧
      art26_beroepOpen b true (Datum.nr ⟨2026, 4, 3⟩) = false := by decide +kernel

/-- Een besluit dat op 30 januari 2026 wordt gemeld, mag bij een afwijkend advies pas op 3 maart worden uitgevoerd: de maand eindigt op zaterdag 28 februari
en schuift door naar maandag 2 maart. -/
theorem wachttijd_weekend : let b : BesluitNaAdvies := ⟨false, Datum.nr ⟨2026, 1, 30⟩, true, false⟩
    b.magUitvoeren (Datum.nr ⟨2026, 3, 2⟩) = false ∧ b.magUitvoeren (Datum.nr ⟨2026, 3, 3⟩) = true ∧ b.mededelingInOrde = true := by decide +kernel

/-- Wat de ondernemingskamer kan doen (art. 26 lid 5). -/
@[artikel "26" 5]
inductive Voorziening where
  /-- De verklaring dat de ondernemer niet in redelijkheid tot het besluit had kunnen komen. -/
  | verklaring
  /-- a: het besluit (deels) intrekken en gevolgen ongedaan maken. -/
  | intrekken
  /-- b: verbod om het besluit (deels) uit te voeren. -/
  | uitvoeringsverbod
  deriving DecidableEq, Repr

/-- Het beroep bij de ondernemingskamer (art. 26 lid 4, 5 en 8). -/
@[artikel "26" 4, artikel "26" 5, artikel "26" 8]
structure Beroepszaak where
  /-- Lid 4: de ondernemer had bij afweging van de belangen niet in redelijkheid tot zijn besluit kunnen komen (oordeel). -/
  onredelijk : Bool
  /-- Lid 5: de raad vroeg om voorzieningen. -/
  voorzieningGevraagd : Bool
  /-- Lid 5: de voorziening zou rechten aantasten die een derde al heeft. -/
  tastRechtenDerdeAan : Bool := false
  deriving DecidableEq, Repr

/-- Art. 26 lid 4 en 5: kan de ondernemingskamer dit in haar einduitspraak doen? -/
@[artikel "26" 4, artikel "26" 5]
def Beroepszaak.mogelijk (z : Beroepszaak) : Voorziening → Bool
  | .verklaring => z.onredelijk
  | .intrekken | .uitvoeringsverbod => z.onredelijk && z.voorzieningGevraagd && !z.tastRechtenDerdeAan

/-- Art. 26 lid 8: hangende het beroep kan zij, "zo nodig onverwijld", voorlopig ingrijpen, met dezelfde middelen en dezelfde grens voor derden. -/
@[artikel "26" 8]
def Beroepszaak.voorlopigMogelijk (z : Beroepszaak) : Voorziening → Bool
  | .verklaring => false
  | .intrekken | .uitvoeringsverbod => z.voorzieningGevraagd && !z.tastRechtenDerdeAan

/-- **Een verkochte fabriek komt niet terug.** Heeft de koper zijn rechten al, dan houdt de raad alleen de verklaring over. Daarom telt de wachttijd van een
maand en de voorlopige voorziening. -/
theorem derde_beschermd (o g : Bool) (v : Voorziening) : (Beroepszaak.mk o g true).mogelijk v = true → v = .verklaring := by
  cases v <;> simp [Beroepszaak.mogelijk]

/-- Bij een redelijk besluit wint de ondernemer, ook als de raad er terecht anders over denkt. Voorlopig ingrijpen kan voordat dat vaststaat. -/
theorem redelijk_besluitBlijft (g d : Bool) (v : Voorziening) : (Beroepszaak.mk false g d).mogelijk v = false ∧
    (Beroepszaak.mk false true false).voorlopigMogelijk .uitvoeringsverbod = true := by cases v <;> cases g <;> cases d <;> decide

/-- Een rechtsmiddel tegen de beschikking van de ondernemingskamer. -/
@[artikel "26" 9]
inductive Rechtsmiddel where
  | hogerBeroep | cassatie | verzet
  deriving DecidableEq, Repr

/-- Art. 26 lid 9: alleen cassatie. -/
@[artikel "26" 9]
def art26_lid9_open (r : Rechtsmiddel) : Bool := r == .cassatie

/-- Art. 26 lid 7: de beslissing over voorzieningen kan worden aangehouden als beiden dat vragen, of als de ondernemer belooft het besluit in te trekken, te
wijzigen of gevolgen ongedaan te maken. -/
@[artikel "26" 7]
def art26_lid7_aanhouden (verzoekOndernemer verzoekRaad toezegging : Bool) : Bool := (verzoekOndernemer && verzoekRaad) || toezegging

/-- **De ondernemer kan de uitspraak niet eenzijdig rekken.** Zonder toezegging moet ook de raad uitstel willen, en na de uitspraak is er één rechtsmiddel. -/
theorem uitstel_nietEenzijdig (r : Rechtsmiddel) : art26_lid7_aanhouden true false false = false ∧ (art26_lid9_open r = true ↔ r = .cassatie) := by
  cases r <;> decide

/-! ## Benoeming en ontslag van een bestuurder (art. 30) -/

/-- Een voorgenomen besluit over een bestuurder (art. 30). -/
@[artikel "30" 1, artikel "30" 3]
inductive Bestuurderbesluit where
  | benoeming | ontslag
  deriving DecidableEq, Repr

/-- De aanvraag om advies over een bestuurder (art. 30 lid 2 en 3). -/
@[artikel "30" 2, artikel "30" 3]
structure Bestuurderaanvraag where
  opTijd : Bool
  beweegredenen : Bool
  /-- Bij een benoeming: gegevens waarmee de raad zich een oordeel over de kandidaat kan vormen. -/
  gegevensKandidaat : Bool := false
  /-- Art. 25 lid 4. -/
  overlegmomenten : Nat
  deriving DecidableEq, Repr

/-- Art. 30 met art. 25 lid 4: de raad kon adviseren. -/
@[artikel "30" 1, artikel "30" 2, artikel "30" 3]
def Bestuurderaanvraag.gelegenheid (a : Bestuurderaanvraag) (b : Bestuurderbesluit) : Bool :=
  a.opTijd && a.beweegredenen && (b != .benoeming || a.gegevensKandidaat) && decide (1 ≤ a.overlegmomenten)

/-- Welk adviesrecht de raad gebruikt. -/
@[artikel "25", artikel "30"]
inductive Adviesrecht where
  | art25 (o : Adviesonderwerp)
  | art30 (b : Bestuurderbesluit)
  deriving DecidableEq, Repr

/-- Art. 26 lid 1 en 30 lid 3: na welk advies er een wachttijd en een beroep bij de ondernemingskamer is. Art. 30 lid 3 neemt van art. 25 alleen lid 4 en lid
5, eerste en tweede volzin, over, en niet lid 6; art. 26 noemt art. 30 niet. -/
@[artikel "26" 1, artikel "30" 3]
def Adviesrecht.metBeroep : Adviesrecht → Bool
  | .art25 o => o.adviesplichtig
  | .art30 _ => false

/-- **Bij een nieuwe directeur mag de raad meepraten, maar niet naar de rechter over de inhoud.** Hij kan wel afdwingen dat hem iets wordt gevraagd (art. 36
lid 2). -/
theorem directeur_geenBeroep (b : Bestuurderbesluit) : (Adviesrecht.art30 b).metBeroep = false ∧ (Adviesrecht.art25 .verplaatsing).metBeroep = true := ⟨rfl, rfl⟩

/-- Wie een directeur benoemt zonder de raad iets over hem te vertellen, heeft niet echt advies gevraagd; bij ontslag geldt die eis niet. -/
theorem kandidaat_gegevens (o b : Bool) (n : Nat) : (Bestuurderaanvraag.mk o b false n).gelegenheid .benoeming = false ∧
    (Bestuurderaanvraag.mk true true false (n + 1)).gelegenheid .ontslag = true := by simp [Bestuurderaanvraag.gelegenheid]

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Een adviesaanvraag is schriftelijk, op tijd, en noemt redenen, gevolgen en maatregelen. -/
theorem aanvraag_elkeEis (s t b g m : Bool) (n : Nat) : (Adviesaanvraag.mk s t b g m n).gelegenheid = true ↔ s = true ∧ t = true ∧ b = true ∧ g = true ∧ m = true ∧ 1 ≤ n := by
  simp [Adviesaanvraag.gelegenheid, Adviesaanvraag.volledig, and_assoc]

/-- Het woord "belangrijk" doet er bij negen onderwerpen toe; zonder dat is er geen advies nodig. -/
theorem belangrijk_beslist (x : Bool) (b : Buitenland) : [Adviesonderwerp.wijzigingWerkzaamheden x, .organisatie x, .investering x, .kredietAantrekken x, .technologie x, .milieumaatregel x,
    .beeindiging true x, .kredietVerstrekken x false].map (·.adviesplichtig b) = List.replicate 8 x ∧ (Adviesonderwerp.samenwerking true x).adviesplichtig = x := by cases x <;> exact ⟨rfl, rfl⟩

/-- Deze onderwerpen zijn altijd adviesplichtig, wat er in het buitenland ook speelt. -/
theorem altijd_adviesplichtig (b : Buitenland) : [Adviesonderwerp.overdrachtZeggenschap, .verplaatsing, .groepsgewijsWerven, .eigenRisico, .adviesopdracht false].all (·.adviesplichtig b) = true := rfl

/-- Ook voorlopig kan de ondernemingskamer niet aan rechten van een derde komen, en alleen als de raad het vraagt. -/
theorem voorlopigeVoorziening_elkeEis (o g d : Bool) (v : Voorziening) : (Beroepszaak.mk o g d).voorlopigMogelijk v = true ↔ v ≠ .verklaring ∧ g = true ∧ d = false := by
  cases v <;> cases g <;> cases d <;> cases o <;> decide

/-- Voor een voorziening in de einduitspraak zijn een onredelijk besluit en een verzoek nodig. -/
theorem voorziening_elkeEis (o g d : Bool) : (Beroepszaak.mk o g d).mogelijk .intrekken = true ↔ o = true ∧ g = true ∧ d = false := by cases o <;> cases g <;> cases d <;> decide

/-- Wie van het advies afwijkt, legt dat uit; wie het volgt, hoeft dat niet. -/
theorem afwijking_uitleg (v m z : Bool) (d : Dag) : (BesluitNaAdvies.mk v d m z).mededelingInOrde = true ↔ v = true ∨ m = true := by cases v <;> cases m <;> cases z <;> simp [BesluitNaAdvies.mededelingInOrde]

/-- De raad kan zelf een einde maken aan de wachttijd. -/
theorem wachttijd_raadZietAf (d e : Dag) (m : Bool) : (BesluitNaAdvies.mk false d m true).magUitvoeren e = true := rfl

/-- Een beroep vóór de kennisgeving bestaat niet, en een gevolgd advies geeft zonder nieuwe feiten geen beroep. -/
theorem beroep_elkeEis (d : Nat) (k : Nat) (h : d < k) (v m z n : Bool) : art26_beroepOpen ⟨v, k, m, z⟩ n d = false ∧ art26_beroepOpen ⟨true, k, m, z⟩ false d = false := by
  have : ¬ k ≤ d := by omega
  simp [art26_beroepOpen, this]

/-- Over een bestuurder adviseren kan alleen op tijd, met redenen, met gegevens over een nieuwe kandidaat en na overleg. -/
theorem bestuurderadvies_elkeEis (t b g : Bool) (n : Nat) : (Bestuurderaanvraag.mk t b g n).gelegenheid .benoeming = true ↔ t = true ∧ b = true ∧ g = true ∧ 1 ≤ n := by
  simp [Bestuurderaanvraag.gelegenheid, and_assoc]

/-- Beiden samen, of een toezegging van de ondernemer: dan kan de uitspraak wachten. -/
theorem aanhouden_elkeEis (o r t : Bool) : art26_lid7_aanhouden o r t = true ↔ (o = true ∧ r = true) ∨ t = true := by cases o <;> cases r <;> cases t <;> decide

end Wetgeving.WetOpDeOndernemingsraden
