import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H03.Toestemming

/-!
# Wiv 2017: beoordelen, bewaren en vernietigen (art. 20, 27, 39 lid 6, 41 lid 9, 43, 47 lid 4 en 48 lid 5 en 6)

Bron: zie `H01/Begrippen.lean`.

De hoofdregel (art. 27): wat met een bijzondere bevoegdheid is verkregen, wordt binnen een jaar op relevantie onderzocht. Wat
niet relevant is of niet is onderzocht, wordt vernietigd. Voor bulkinterceptie geldt een langere termijn (art. 48).
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-! ## Art. 27 en 48: relevantie -/

/-- Hoe het met het onderzoek naar de relevantie staat. Relevant is ook wat voor een ander lopend onderzoek onder de
onderzoekstaken van belang is. -/
@[artikel "27" 1, artikel "48" 5]
inductive Relevantie where
  | nietOnderzocht | nietRelevant | relevant
  deriving DecidableEq, Repr

/-- Gegevens die met een bijzondere bevoegdheid zijn verkregen. -/
@[artikel "27", artikel "48" 5, artikel "48" 6]
structure Verkregen where
  met : Bevoegdheid
  verworven : Dag
  relevantie : Relevantie
  /-- Art. 27 lid 3: de eenmalige verlenging in maanden (0: geen), door het hoofd van de dienst. -/
  verlengingMaanden : Nat := 0
  /-- Art. 48 lid 5: de dag waarop versleutelde bulk is ontsleuteld. -/
  ontsleuteld : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 27 lid 3: ten hoogste zes maanden, één keer. -/
@[artikel "27" 3]
def art27_lid3_verlenging (gevraagd : Nat) : Nat := min gevraagd 6

/-- De eerste dag waarop gegevens die niet zijn onderzocht weg moeten zijn. Bij bulk drie jaar na verwerving of na het
ontsleutelen (art. 48 lid 5), anders een jaar, eventueel verlengd (art. 27 lid 1 en 3). De verlenging van art. 27 lid 3 ziet
alleen op "de termijn van een jaar" en dus niet op bulk. -/
@[artikel "27" 1, artikel "27" 3, artikel "48" 5]
def Verkregen.vernietigenVanaf (v : Verkregen) : Dag :=
  if v.met == .bulkinterceptie then (Termijn.jaren 3).eind (v.ontsleuteld.getD v.verworven)
  else Kalender.maandenLater v.verworven (12 + art27_lid3_verlenging v.verlengingMaanden)

/-- Art. 27 lid 1 en 48 lid 5: moeten de gegevens op deze dag vernietigd worden? Niet-relevante gegevens terstond. -/
@[artikel "27" 1, artikel "48" 5]
def Verkregen.moetVernietigd (v : Verkregen) (dag : Dag) : Bool :=
  match v.relevantie with
  | .relevant => false
  | .nietRelevant => true
  | .nietOnderzocht => decide (v.vernietigenVanaf ≤ dag)

/-- Niet-relevante gegevens mogen nooit blijven, ook niet bij bulk. -/
theorem nietRelevant_direct (v : Verkregen) (dag : Dag) (h : v.relevantie = .nietRelevant) : v.moetVernietigd dag = true := by
  simp [Verkregen.moetVernietigd, h]

/-- Meer dan zes maanden verlengen heeft geen effect. -/
theorem art27_lid3_maximum (v : Verkregen) (h : v.met ≠ .bulkinterceptie) (n : Nat) (hn : 6 ≤ n) :
    ({ v with verlengingMaanden := n }).vernietigenVanaf = Kalender.maandenLater v.verworven 18 := by
  have : min n 6 = 6 := Nat.min_eq_right hn
  simp [Verkregen.vernietigenVanaf, h, art27_lid3_verlenging, this]

/-- Art. 48 lid 6: hoe lang versleutelde bulk versleuteld mag blijven liggen, na zoveel verlengingen van telkens ten hoogste
drie jaar. -/
@[artikel "48" 6]
def art48_lid6_versleuteldTot (verworven : Dag) (verlengingen : Nat) : Dag :=
  (Termijn.jaren (3 + 3 * verlengingen)).eind verworven

/-- Een dataset die op 1 mei 2018 is verworven. -/
private def verworven2018 : Dag := Datum.nr ⟨2018, 5, 1⟩

/-- **Ongeziene bulk kan zes jaar blijven liggen, zonder dat iemand iets verlengt.** De drie jaar van art. 48 lid 5 begint
opnieuw bij het ontsleutelen, en dat kan nog op de laatste dag van lid 6. Voor een gewone tap is het uiterlijk anderhalf
jaar. Elke verlenging van lid 6 voegt drie jaar toe; de wet noemt geen maximum. -/
theorem art48_zesJaar :
    let laatste := art48_lid6_versleuteldTot verworven2018 0 - 1
    (Verkregen.mk .bulkinterceptie verworven2018 .nietOnderzocht 0 (some laatste)).vernietigenVanaf = Datum.nr ⟨2024, 4, 30⟩ ∧
      (Verkregen.mk .tap verworven2018 .nietOnderzocht 6 none).vernietigenVanaf = Datum.nr ⟨2019, 11, 1⟩ ∧
      art48_lid6_versleuteldTot verworven2018 9 = Datum.nr ⟨2048, 5, 1⟩ := by decide +kernel

/-- Art. 47 lid 4: ontvangen gegevens bij het zoeken naar een onbekend nummer: weg als zij niet over dat nummer gaan. Art. 47
lid 8: hetzelfde voor niet-militair verkeer. -/
@[artikel "47" 4, artikel "47" 8]
def bijvangstTerstondVernietigen (b : Bevoegdheid) (betreftNummerOfMilitairVerkeer : Bool) : Bool :=
  (b == .tap || b == .tapMilitairVerkeer) && !betreftNummerOfMilitairVerkeer

/-- Bij de gerichte tap en het militaire verkeer gaat bijvangst direct weg; ongerichte bulk kent die regel niet, want daar is
de bijvangst het doel. -/
theorem bijvangst_nietBijBulk : bijvangstTerstondVernietigen .tapMilitairVerkeer false = true ∧
    bijvangstTerstondVernietigen .bulkinterceptie false = false := by decide

/-! ## Art. 27 lid 2: advocaat en cliënt -/

/-- Vertrouwelijke communicatie tussen advocaat en cliënt die onbedoeld is meegekomen. -/
@[artikel "27" 2]
structure Advocatengegevens where
  /-- Verkregen in een geval van art. 30 lid 3: de rechtbank gaf al vooraf toestemming. -/
  volgensArt30Lid3 : Bool
  noodzakelijkVoorOnderzoek : Bool
  toestemmingRechtbank : Bool
  deriving DecidableEq, Repr

/-- Art. 27 lid 2: terstond vernietigen, tenzij verdere verwerking noodzakelijk is en de rechtbank Den Haag dat toestaat. -/
@[artikel "27" 2]
def Advocatengegevens.moetVernietigd (a : Advocatengegevens) : Bool :=
  !a.volgensArt30Lid3 && !(a.noodzakelijkVoorOnderzoek && a.toestemmingRechtbank)

/-- **Over gesprekken van een advocaat met zijn cliënt beslist altijd de rechtbank.** Wordt een advocaat zelf afgeluisterd,
dan beslist de rechtbank vooraf; komt hij toevallig in beeld, dan beslist zij achteraf. Voor een journalist die toevallig in
beeld komt, bestaat geen regel als art. 27 lid 2. -/
theorem advocaat_altijdRechtbank (a : Advocatengegevens) (d : Dienst) (b : Bevoegdheid) (g : Grond) (hb
    : b.paragraaf = .bijzonder)
    (h : a.moetVernietigd = false) :
    a.toestemmingRechtbank = true ∨ (a.volgensArt30Lid3 = true ∧
      (Inzet.mk d b g (.advocaat true)).rechtbankWegensGeheim = true) := by
  obtain ⟨v, n, t⟩ := a
  cases v <;> cases n <;> cases t <;> simp_all [Advocatengegevens.moetVernietigd, Inzet.rechtbankWegensGeheim, Doelwit.beschermd]

/-! ## Art. 20: verwijderen en vernietigen -/

/-- Verwijderde gegevens en wat vernietiging tegenhoudt (art. 20 lid 1–5). -/
@[artikel "20"]
structure Gegevensbestand where
  /-- Lid 1: geen betekenis (meer) voor het doel. -/
  zonderBetekenis : Bool := false
  /-- Lid 2: ten onrechte verwerkt. -/
  tenOnrechte : Bool := false
  /-- Lid 3: wettelijke regels over bewaring staan in de weg. -/
  bewaarplicht : Bool := false
  /-- Lid 4: een aanvraag tot kennisneming (art. 76 of 80) loopt nog, of de aanvrager kon na toewijzing nog geen kennis nemen. -/
  inzageLoopt : Bool := false
  /-- Lid 5: van belang voor een klacht, bezwaar of procedure die nog niet onherroepelijk is afgelopen. -/
  procedureLoopt : Bool := false
  deriving DecidableEq, Repr

@[artikel "20" 1, artikel "20" 2]
def Gegevensbestand.verwijderen (g : Gegevensbestand) : Bool := g.zonderBetekenis || g.tenOnrechte

@[artikel "20" 3, artikel "20" 4, artikel "20" 5]
def Gegevensbestand.vernietigen (g : Gegevensbestand) : Bool :=
  g.verwijderen && !(g.bewaarplicht || g.inzageLoopt || g.procedureLoopt)

/-- **Verwijderd is nog niet vernietigd.** Wie inzage vraagt of klaagt, houdt de vernietiging tegen, maar de gegevens blijven
verwijderd uit het gebruik. -/
theorem art20_opschorting (g : Gegevensbestand) (h : g.verwijderen = true) (hp : (g.inzageLoopt || g.procedureLoopt) = true) :
    g.verwijderen = true ∧ g.vernietigen = false := by
  refine ⟨h, ?_⟩
  cases hi : g.inzageLoopt <;> simp_all [Gegevensbestand.vernietigen]

/-- Art. 20 lid 2: onjuiste gegevens worden verbeterd en ten onrechte verwerkte verwijderd; ontvangers horen dat zo spoedig
mogelijk. -/
@[artikel "20" 2]
def art20_lid2_hersteld (onjuist tenOnrechte verbeterd verwijderd ontvangersIngelicht : Bool) : Bool :=
  (!onjuist || (verbeterd && ontvangersIngelicht)) && (!tenOnrechte || (verwijderd && ontvangersIngelicht))

/-- Verbeteren zonder de ontvangers in te lichten is niet genoeg. -/
theorem art20_lid2_ontvangers (t v w : Bool) : art20_lid2_hersteld true t v w false = false := by
  cases t <;> cases v <;> cases w <;> rfl

/-! ## Art. 39 lid 6 en 41 lid 9: identiteit van bronnen -/

/-- Art. 39 lid 6 en 41 lid 9: gegevens over de identiteit van een heimelijke informant of een agent gaan dertig jaar na het
einde van de medewerking weg. -/
@[artikel "39" 6, artikel "41" 9]
def bronidentiteitVernietigen (medewerkingBeeindigd : Dag) : Dag := (Termijn.jaren 30).eind medewerkingBeeindigd

/-! ## Art. 43: celmateriaal en DNA-profiel -/

/-- Art. 43 lid 4: de laatste termijn voor het onderzoek: drie maanden, met toestemming ten hoogste drie maanden langer. -/
@[artikel "43" 4]
def art43_lid4_onderzoekVoor (vergaard : Dag) (verlengd : Bool) : Dag :=
  Kalender.maandenLater vergaard (if verlengd then 6 else 3)

/-- Art. 43 lid 5: het celmateriaal is binnen drie maanden na het onderzoek vernietigd (het voorwerp zo mogelijk
teruggeplaatst). -/
@[artikel "43" 5]
def art43_lid5_materiaalWegVoor (onderzocht : Dag) : Dag := (Termijn.maanden 3).eind onderzocht

/-- Art. 43 lid 7: hoe lang een DNA-profiel in jaren blijft, na verlengingen van elk ten hoogste vijf jaar; in totaal niet
meer dan dertig. -/
@[artikel "43" 7]
def art43_lid7_bewaarjaren (verlengingen : List Nat) : Nat := min 30 (5 + (verlengingen.map (min 5 ·)).sum)

/-- **Een DNA-profiel blijft nooit langer dan dertig jaar, en dat vraagt ten minste vijf verlengingen.** Dertig jaar is ook
de termijn voor de identiteit van een bron. -/
theorem art43_lid7_grens (l : List Nat) :
    art43_lid7_bewaarjaren l ≤ 30 ∧ (art43_lid7_bewaarjaren l = 30 → 5 ≤ l.length) ∧
      art43_lid7_bewaarjaren [5, 5, 5, 5, 5] = 30 := by
  have hs : ∀ l : List Nat, (l.map (min 5 ·)).sum ≤ 5 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have := hs l
  refine ⟨Nat.min_le_left .., ?_, by decide⟩
  unfold art43_lid7_bewaarjaren
  omega

/-- Het materiaal zelf is na uiterlijk negen maanden weg: van een voorwerp van 1 mei 2023 moet het celmateriaal, met de
langste termijnen, vóór 1 februari 2024 zijn vernietigd. De identiteit van een agent die op die dag stopte, blijft tot 2053.
-/
theorem art43_materiaal :
    art43_lid5_materiaalWegVoor (art43_lid4_onderzoekVoor (Datum.nr ⟨2023, 5, 1⟩) true) = Datum.nr ⟨2024, 2, 1⟩ ∧
      bronidentiteitVernietigen (Datum.nr ⟨2023, 5, 1⟩) = Datum.nr ⟨2053, 5, 1⟩ := by decide +kernel

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
