import Basis.Verwijzing
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.NietIngezetenen

/-!
# Wet BRP, hoofdstuk 3: de verstrekking van gegevens uit de basisregistratie (art. 3.1–3.24)

Bron: BWBR0033715, toestand 1 oktober 2026 (zie `H01/Algemeen.lean`).

De wet kent drie routes (afdeling 1):
* § 1, art. 3.1–3.3: systematische verstrekking door Onze Minister, op grond van een
  autorisatiebesluit (overheidsorganen) of een AMvB (derden met een gewichtig maatschappelijk
  belang);
* § 2, art. 3.4–3.6: andere verstrekking door het college van *elke* gemeente, over *alle*
  ingeschrevenen;
* § 3, art. 3.7–3.9: verstrekking door het college van de *bijhoudingsgemeente* volgens een
  gemeentelijke verordening, over de eigen ingeschrevenen.

Daarnaast de verstrekking aan de Caribische delen (art. 3.12), voor historisch, statistisch of
wetenschappelijk onderzoek (art. 3.13) en niet herleidbare informatie (art. 3.14).
Afdeling 2 (art. 3.19–3.24) geeft de burger rechten over de verstrekkingen.
-/

namespace Wetgeving.WetBasisregistratiePersonen

/-! ## Afdeling 1, § 1: verstrekking door Onze Minister -/

/-- Feiten bij een autorisatiebesluit (art. 3.2). -/
@[artikel "3.2"]
structure Art3_2_Verzoek where
  /-- Lid 2: het verzoek bevat de gronden en de gegevens. -/
  grondenEnGegevens : Bool
  /-- Lid 3: het overheidsorgaan toont aan dat de gegevens noodzakelijk zijn voor zijn taak. -/
  noodzakelijkAangetoond : Bool
  /-- Lid 8: de verstrekking is zo dat § 2 aangewezen is. -/
  paragraaf2Aangewezen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3.2: Onze Minister kan het besluit nemen (lid 1–3); hij kan weigeren als § 2 aangewezen
is (lid 8). Het besluit wordt bekendgemaakt in de Staatscourant (lid 6). -/
@[artikel "3.2"]
def art3_2_besluitMogelijk (v : Art3_2_Verzoek) : Bool :=
  v.grondenEnGegevens && v.noodzakelijkAangetoond && !v.paragraaf2Aangewezen

/-- Art. 3.2 lid 4: wat het autorisatiebesluit ten minste regelt. -/
@[artikel "3.2" 4]
structure Art3_2_Besluit where
  categorieenPersonen : List String
  gegevens : List String
  gevallen : List String
  /-- Lid 5: voorschriften en beperkingen. -/
  voorschriften : List String := []
  bekendgemaaktInStaatscourant : Bool
  deriving DecidableEq, Repr

/-- Art. 3.2 lid 4 en 6: een volledig autorisatiebesluit. -/
@[artikel "3.2" 4]
def Art3_2_Besluit.volledig (b : Art3_2_Besluit) : Bool :=
  !b.categorieenPersonen.isEmpty && !b.gegevens.isEmpty && !b.gevallen.isEmpty &&
    b.bekendgemaaktInStaatscourant

/-- Art. 3.3 lid 2: de soort werkzaamheden van derden die een AMvB kan aanwijzen. -/
@[artikel "3.3" 2]
inductive Art3_3_Werkzaamheid where
  | samenhangMetOverheidstaak
  | voorzieningVanOverheidszorg
  | anderszinsGerechtvaardigd
  deriving DecidableEq, Repr

/-- Art. 3.3 lid 4, 3.6 lid 4 en 4.16a lid 3: voorhang van vier weken. -/
@[artikel "3.3" 4]
def voorhangDagen : Nat := weken 4

/-! ## Afdeling 1, § 2: verstrekking door het college (elke gemeente) -/

/-- Art. 3.4: § 2 geldt voor niet-systematische verstrekking, over alle ingeschrevenen. -/
@[artikel "3.4"]
def art3_4_vanToepassing (systematisch : Bool) : Bool := !systematisch

/-- Art. 3.6 lid 1: de grondslag voor verstrekking aan een derde door het college. -/
@[artikel "3.6" 1]
inductive Art3_6_Grond where
  /-- a: het gebruik is voorgeschreven in een algemeen verbindend voorschrift. -/
  | voorgeschreven
  /-- b: voorafgaande schriftelijke toestemming van de ingeschrevene. -/
  | toestemming
  /-- c: een bij AMvB aangewezen werkzaamheid met een gewichtig maatschappelijk belang. -/
  | amvb
  deriving DecidableEq, Repr

/-- Art. 3.5 lid 1 en 4: verstrekking aan een overheidsorgaan, als noodzakelijk voor de goede
taakvervulling en § 1 niet aangewezen is. -/
@[artikel "3.5"]
def art3_5_verstrekken (noodzakelijk grondenVermeld paragraaf1Aangewezen : Bool) : Bool :=
  noodzakelijk && grondenVermeld && !paragraaf1Aangewezen

/-! ## Afdeling 1, § 3: verstrekking door de bijhoudingsgemeente -/

/-- Art. 3.9 lid 4: de gegevens die op grond van § 3 aan derden mogen worden verstrekt. -/
@[artikel "3.9" 4]
inductive Art3_9_Gegeven where
  | naam
  | geslacht
  | geslachtsnaamPartner
  | naamgebruik
  | adres
  | bijhoudingsgemeente
  | geboortedatum
  | overlijdensdatum
  /-- Alle andere gegevens (BSN, nationaliteit, ouders, verblijfsrecht, ...). -/
  | overig
  deriving DecidableEq, Repr

@[artikel "3.9" 4]
def art3_9_lid4_toegestaan : Art3_9_Gegeven → Bool
  | .overig => false
  | _ => true

/-- Feiten bij art. 3.9 (verstrekking aan een derde volgens een gemeentelijke verordening). -/
@[artikel "3.9"]
structure Art3_9_Feiten where
  /-- Lid 1: de verordening voorziet in de verstrekking. -/
  verordeningVoorziet : Bool
  /-- Lid 1 onder a. -/
  toestemming : Bool := false
  /-- Lid 1 onder b en lid 2: een in de verordening aangewezen werkzaamheid met een gewichtig
  maatschappelijk belang voor de gemeente. -/
  aangewezenWerkzaamheid : Bool := false
  /-- Lid 2: noodzakelijk voor een gerechtvaardigd belang, en de belangen of rechten van de
  ingeschrevene staan er niet aan in de weg (open norm). -/
  belangenafweging : Bool := false
  /-- Lid 3: de ontvanger zit buiten de Europese Unie. -/
  buitenEU : Bool := false
  /-- Lid 3: een verdrag of besluit van een volkenrechtelijke organisatie voorziet erin. -/
  verdrag : Bool := false
  /-- Lid 4. -/
  gegevens : List Art3_9_Gegeven
  /-- Art. 3.7 lid 2: de ingeschrevene staat in deze gemeente ingeschreven. -/
  eigenIngeschrevene : Bool
  /-- Art. 3.21 lid 1 onder b: er is een aantekening van geheimhouding. -/
  geheimhouding : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3.7–3.9 en 3.21 lid 1 onder b: mag het college van de bijhoudingsgemeente aan de derde
verstrekken? -/
@[artikel "3.9"]
def art3_9_verstrekken (f : Art3_9_Feiten) : Bool :=
  let grond := f.toestemming ||
    (f.aangewezenWerkzaamheid && f.belangenafweging && (!f.buitenEU || f.verdrag))
  f.eigenIngeschrevene && f.verordeningVoorziet && grond && f.gegevens.all art3_9_lid4_toegestaan &&
    !f.geheimhouding

/-- Een BSN kan nooit op grond van art. 3.9 aan een derde worden verstrekt. -/
theorem art3_9_geenBsn (f : Art3_9_Feiten) (h : f.gegevens.contains .overig = true) :
    art3_9_verstrekken f = false := by
  have : f.gegevens.all art3_9_lid4_toegestaan = false := by
    rw [List.all_eq_false]
    exact ⟨.overig, by simpa using h, by simp [art3_9_lid4_toegestaan]⟩
  simp [art3_9_verstrekken, this]

/-- Bij geheimhouding verstrekt de bijhoudingsgemeente niets op grond van art. 3.9, ook niet met
toestemming van de ingeschrevene zelf. -/
theorem art3_21_geheimhoudingWintVanToestemming (f : Art3_9_Feiten) (h : f.geheimhouding = true) :
    art3_9_verstrekken f = false := by
  simp [art3_9_verstrekken, h]

/-- Bevinding: art. 3.21 lid 1 onder b sluit verstrekking op grond van art. 3.9 bij geheimhouding
geheel uit, ook als de ingeschrevene voorafgaand schriftelijk toestemming heeft gegeven (art. 3.9
lid 1 onder a). Wie geheimhouding heeft gevraagd en toch wil dat een derde zijn adres krijgt, moet
eerst de geheimhouding laten opheffen. Voor art. 3.6 onder b (toestemming) geldt de beperking
alleen "voor zover de beperking van de verstrekking van toepassing is". -/
theorem art3_21_toestemmingBijGeheimhouding :
    art3_9_verstrekken { verordeningVoorziet := true, toestemming := true, gegevens := [.adres],
                         eigenIngeschrevene := true, geheimhouding := true } = false := rfl

/-! ## De route kiezen -/

/-- De verstrekkende instantie en de grondslag. -/
inductive Route where
  /-- § 1: Onze Minister, systematisch. -/
  | minister (art : Verstrekkingsgrond)
  /-- § 2: het college van een willekeurige gemeente. -/
  | collegeElkeGemeente (art : Verstrekkingsgrond)
  /-- § 3: het college van de bijhoudingsgemeente. -/
  | bijhoudingsgemeente (art : Verstrekkingsgrond)
  | geen
  deriving DecidableEq, Repr

/-- Feiten over een gevraagde verstrekking. -/
structure Verzoek where
  ontvanger : Ontvanger
  systematisch : Bool
  /-- Er is een autorisatiebesluit (3.2) of een AMvB-aanwijzing (3.3, 3.6 lid 2). -/
  autorisatieOfAmvb : Bool := false
  noodzakelijkVoorTaak : Bool := false
  grondDerdeArt3_6 : Option Art3_6_Grond := none
  /-- Het overheidsorgaan is een orgaan van de bijhoudingsgemeente (art. 3.8). -/
  orgaanVanBijhoudingsgemeente : Bool := false
  verordeningVoorziet : Bool := false
  deriving DecidableEq, Repr

/-- Afdeling 1: de route voor een verzoek. -/
def route (v : Verzoek) : Route :=
  let o := v.ontvanger
  if v.systematisch then
    if o.overheidsorgaan && v.autorisatieOfAmvb then .minister .art3_2
    else if art1_1_u_derde o && v.autorisatieOfAmvb then .minister .art3_3
    else .geen
  else if o.overheidsorgaan then
    if v.orgaanVanBijhoudingsgemeente && v.verordeningVoorziet && v.noodzakelijkVoorTaak then
      .bijhoudingsgemeente .art3_8
    else if v.noodzakelijkVoorTaak then .collegeElkeGemeente .art3_5
    else .geen
  else if art1_1_u_derde o then
    match v.grondDerdeArt3_6 with
    | some _ => .collegeElkeGemeente .art3_6
    | none => if v.verordeningVoorziet then .bijhoudingsgemeente .art3_9 else .geen
  else .geen

/-- Zonder noodzaak voor de taak krijgt een overheidsorgaan buiten de systematische route niets. -/
theorem route_overheidZonderNoodzaak (o : Ontvanger) (h : o.overheidsorgaan = true) :
    route { ontvanger := o, systematisch := false } = .geen := by
  simp [route, h]

/-! ## Afdeling 1, § 4: overige bepalingen -/

/-- Art. 3.10 lid 1: een gegeven met een aantekening (art. 2.26, 2.59, 2.76, 2.81 lid 2) wordt
alleen met die aantekening verstrekt. -/
@[artikel "3.10" 1]
def art3_10_metAantekening (aantekeningen : List Aantekening) : List Aantekening := aantekeningen

/-- Art. 3.10 lid 2: bij gegevens over niet-ingezetenen (art. 2.70 lid 2 en 3) wordt de bron of
rechtsgrond meegedeeld, en bij een opgave ook welk bestuursorgaan die deed. -/
@[artikel "3.10" 2]
def art3_10_lid2_bronVermelden (h : Art2_70_Herkomst) : Bool :=
  match h with
  | .bsn => false
  | _ => true

/-- Art. 3.11 lid 1 en 3.22: de bewaartermijn van de aantekening van een verstrekking, en de
periode waarover de burger kan vragen. -/
@[artikel "3.11"]
def art3_11_jaren : Nat := 20

/-- Art. 3.11 lid 2: geen aantekening bij bij AMvB bepaalde verstrekkingen in verband met de
staatsveiligheid of strafrechtelijke opsporing. -/
@[artikel "3.11" 2]
def art3_11_aantekeningHouden (uitgezonderdVeiligheidOfOpsporing : Bool) : Bool :=
  !uitgezonderdVeiligheidOfOpsporing

/-- Feiten bij art. 3.13 (andere verstrekking). -/
@[artikel "3.13"]
structure Art3_13_Feiten where
  amvbVoorziet : Bool
  /-- a: historische, statistische of wetenschappelijke doeleinden. -/
  onderzoeksdoel : Bool
  /-- b (open norm). -/
  levenssfeerNietOnevenredigGeschaad : Bool
  /-- c. -/
  voorzieningenOntvanger : Bool
  deriving DecidableEq, Repr

@[artikel "3.13"]
def art3_13_toegestaan (f : Art3_13_Feiten) : Bool :=
  f.amvbVoorziet && f.onderzoeksdoel && f.levenssfeerNietOnevenredigGeschaad &&
    f.voorzieningenOntvanger

/-- Art. 3.14: Onze Minister kan niet-herleidbare informatie ter beschikking stellen. -/
@[artikel "3.14"]
def art3_14_toegestaan (herleidbaar : Bool) : Bool := !herleidbaar

/-- Art. 3.15: een gewaarmerkt afschrift over een vreemdeling zonder actuele
verblijfsrechtgegevens vermeldt dat. -/
@[artikel "3.15"]
def art3_15_vermelding (vreemdeling actueelVerblijfsrecht gewaarmerktAfschrift : Bool) : Bool :=
  vreemdeling && !actueelVerblijfsrecht && gewaarmerktAfschrift

/-- Art. 3.16: een derde mag het BSN gebruiken voor zover nodig voor de juiste verstrekking aan
hem uit de basisregistratie. -/
@[artikel "3.16"]
def art3_16_bsnGebruik (nodigVoorJuisteVerstrekking : Bool) : Bool := nodigVoorJuisteVerstrekking

/-- Art. 3.17: is de verstrekking kosteloos? Lid 1 en 2: op grond van 3.2, 3.3, 3.13 en 3.14
(onverminderd de bijdrage van art. 1.14); lid 3: andere verstrekkingen aan overheidsorganen en op
grond van art. 3.12. Verstrekking aan derden via § 2 of § 3 mag dus geld kosten. -/
@[artikel "3.17"]
def art3_17_kosteloos (g : Verstrekkingsgrond) (aanOverheidsorgaan : Bool) : Bool :=
  match g with
  | .art3_2 | .art3_3 | .art3_13 | .art3_14 | .art3_12 => true
  | _ => aanOverheidsorgaan

/-- Bevinding: "kosteloos" in art. 3.17 lid 1 geldt "onverminderd art. 1.14". Ontvangers op grond
van art. 3.2, 3.3, 3.13 en 3.14 betalen dus niet per verstrekking, maar wel een bijdrage in de
kosten van de uitvoering van de wet. -/
theorem art3_17_art1_14 (g : Verstrekkingsgrond) (h : art1_14_bijdrageplichtig g = true) :
    art3_17_kosteloos g false = true := by
  cases g <;> simp_all [art1_14_bijdrageplichtig, art3_17_kosteloos]

/-- Art. 3.18: een beslissing op grond van afdeling 1 over het verstrekken van gegevens of het ter beschikking
stellen van informatie (`overVerstrekking`) geldt als besluit in de zin van de Awb; een andere beslissing
alleen als zij aan art. 1:3 Awb voldoet. -/
@[artikel "3.18"]
def art3_18_besluitAwb (overVerstrekking : Bool) (f : Awb.Besluitfeiten) : Prop :=
  overVerstrekking = true ∨ Awb.art1_3_besluit f

/-! ## Afdeling 2: de rechten van de burger -/

/-- Art. 3.19: waar de verzoeken van art. 3.22–3.23 en 3.22a kunnen worden ingediend. Art. 3.22
en 3.23 bij elke gemeente of Onze Minister (via een inschrijfvoorziening); art. 3.22a alleen
elektronisch bij Onze Minister. -/
@[artikel "3.19"]
inductive Art3_19_Verzoek where
  | art3_22
  | art3_22a
  | art3_23
  deriving DecidableEq, Repr

@[artikel "3.19"]
def art3_19_loketToegestaan : Art3_19_Verzoek → Loket → Bool
  | .art3_22a, .minister => true
  | .art3_22a, _ => false
  | _, _ => true

/-- Art. 3.21 lid 1: de grondslagen die bij geheimhouding vervallen. Bij 3.3 en 3.6 voor zover de
beperking van toepassing is (de AMvB bepaalt dat, art. 3.3 lid 1, 3.6 lid 2); 3.9 altijd. -/
@[artikel "3.21" 1]
def art3_21_lid1_uitgesloten (g : Verstrekkingsgrond) (beperkingVanToepassing : Bool) : Bool :=
  match g with
  | .art3_9 => true
  | .art3_3 | .art3_6 => beperkingVanToepassing
  | _ => false

/-- Art. 3.21 lid 2: toch verstrekken op grond van art. 3.6 lid 1 onder a of c als de persoonlijke
levenssfeer niet onevenredig wordt geschaad; na bekendmaking aan betrokkene en na afloop van een
in de beschikking gestelde termijn (lid 3). -/
@[artikel "3.21" 2]
def art3_21_lid2_toch (grond : Art3_6_Grond) (nietOnevenredig : Bool) (dag termijnEinde : Dag) :
    Bool :=
  grond != .toestemming && nietOnevenredig && decide (termijnEinde ≤ dag)

/-- Geheimhouding raakt overheidsorganen niet: art. 3.2, 3.5 en 3.8 vallen buiten art. 3.21. -/
theorem art3_21_nietVoorOverheid (b : Bool) :
    art3_21_lid1_uitgesloten .art3_2 b = false ∧ art3_21_lid1_uitgesloten .art3_5 b = false ∧
    art3_21_lid1_uitgesloten .art3_8 b = false := ⟨rfl, rfl, rfl⟩

/-- Art. 3.21 lid 5: het college maakt het recht op geheimhouding ten minste eens per jaar bekend. -/
@[artikel "3.21" 5]
def art3_21_lid5_bekendmakingenPerJaar : Nat := 1

/-- Art. 3.22 lid 2 (en 3.22a lid 3, 3.23 lid 3): wanneer het college niet meedeelt aan wie is
verstrekt. -/
@[artikel "3.22" 2]
def art3_22_mededelen (geenAantekeningArt3_11 belangVeiligheidOfOpsporing : Bool) : Bool :=
  !geenAantekeningArt3_11 && !belangVeiligheidOfOpsporing

/-- Art. 3.22 lid 1: verstrekkingen in de twintig jaar voor het verzoek. -/
@[artikel "3.22" 1]
def art3_22_binnenPeriode (verzoekJaar verstrekkingJaar : Nat) : Bool :=
  decide (verstrekkingJaar ≤ verzoekJaar) && decide (verzoekJaar < verstrekkingJaar + art3_11_jaren)

/-- Art. 3.22a lid 2: de elektronische inzage bij Onze Minister kan niet voor minderjarigen
onder 16. -/
@[artikel "3.22a" 2]
def art3_22a_mogelijk (leeftijdBetrokkene : Nat) : Bool := decide (16 ≤ leeftijdBetrokkene)

/-- Art. 3.23 lid 2: het verzoek om de ontvangers van een correctie op de hoogte te brengen kan
tot acht weken nadat betrokkene van de wijziging kennis kon nemen. -/
@[artikel "3.23" 2]
def art3_23_tijdig (kennisname verzoek : Dag) : Bool := decide (verzoek ≤ kennisname + weken 8)

/-- Art. 3.23 lid 1: het college meldt de correctie aan de ontvangers, tenzij dat onmogelijk
blijkt of een onevenredige inspanning kost. -/
@[artikel "3.23" 1]
def art3_23_melden (tijdig onmogelijkOfOnevenredig : Bool) : Bool :=
  tijdig && !onmogelijkOfOnevenredig

/-! ## Overige artikelen van hoofdstuk 3 -/

/-- Art. 3.1: § 1 (Onze Minister) geldt voor de systematische verstrekking; welke verstrekkingen
systematisch zijn, bepaalt de AMvB (lid 2). -/
@[artikel "3.1"]
def art3_1_verstrekker (systematisch : Bool) : Orgaan :=
  if systematisch then .onzeMinister else college

/-- Art. 3.7 lid 2: § 3 geldt alleen voor de eigen ingeschrevenen van de bijhoudingsgemeente. -/
@[artikel "3.7" 2]
def art3_7_vanToepassing (bijhoudingsgemeente : Bool) : Bool := bijhoudingsgemeente

/-- Art. 3.8 lid 2: aan een eigen orgaan van de gemeente alleen voor zover noodzakelijk voor de
goede taakvervulling (lid 1: nadere regels bij verordening). -/
@[artikel "3.8" 2]
def art3_8_verstrekken (noodzakelijk : Bool) : Bool := noodzakelijk

/-- Art. 3.12: verstrekking aan de Caribische delen van het Koninkrijk, alle bij of krachtens
AMvB. -/
@[artikel "3.12"]
inductive Art3_12_Ontvanger where
  /-- Lid 1: de beheerder van een basisadministratie in Aruba, Curaçao, Sint Maarten of een
  openbaar lichaam. -/
  | basisadministratie (g : CaribischGebied)
  /-- Lid 2: een aangewezen autoriteit voor een taak krachtens rijkswet. -/
  | autoriteitRijkswet (g : CaribischGebied)
  /-- Lid 3: autoriteiten voor andere aangewezen taken. -/
  | autoriteitAndereTaak (g : CaribischGebied)
  deriving DecidableEq, Repr

/-- Art. 3.12 lid 4: bij lid 2 en 3 regelt de AMvB de kosten; lid 1 niet. Art. 3.17 lid 3 maakt
alle verstrekkingen op grond van art. 3.12 toch kosteloos. -/
@[artikel "3.12" 4]
def art3_12_kostenregeling : Art3_12_Ontvanger → Bool
  | .basisadministratie _ => false
  | _ => true

/-- Bevinding: art. 3.12 lid 4 eist een kostenregeling voor verstrekkingen op grond van lid 2 en 3,
terwijl art. 3.17 lid 3 bepaalt dat verstrekkingen op grond van art. 3.12 kosteloos zijn. De
kostenregeling kan dus alleen bepalen dat er niets wordt vergoed, of zij gaat over iets anders dan
de verstrekking zelf. -/
theorem art3_12_art3_17_spanning :
    art3_12_kostenregeling (.autoriteitRijkswet .aruba) = true ∧
    art3_17_kosteloos .art3_12 false = true := ⟨rfl, rfl⟩

/-- Art. 3.20: de betrokkene krijgt zijn eigen gegevens via het inzagerecht (art. 15 AVG met
art. 2.55, of art. 2.81 en 2.55 bij niet-ingezetenen). -/
@[artikel "3.20"]
def art3_20_grondslag (ingezetene : Bool) : List String :=
  if ingezetene then ["AVG 15", "2.55"] else ["AVG 15", "2.81", "2.55"]

/-- Art. 3.20a: art. 18 AVG geldt niet voor de verstrekking (zie ook art. 2.58a). -/
@[artikel "3.20a"]
def art3_20a_avgArt18VanToepassing : Bool := false

/-- Art. 3.24: een beslissing op een verzoek van afdeling 2 geldt als besluit in de zin van de Awb; een andere
beslissing (`none`) alleen als zij aan art. 1:3 Awb voldoet. -/
@[artikel "3.24"]
def art3_24_besluitAwb (v : Option Art3_19_Verzoek) (f : Awb.Besluitfeiten) : Prop :=
  v.isSome = true ∨ Awb.art1_3_besluit f

end Wetgeving.WetBasisregistratiePersonen
