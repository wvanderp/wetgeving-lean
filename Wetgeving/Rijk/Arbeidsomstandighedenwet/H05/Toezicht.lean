import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Toezicht
import Wetgeving.Rijk.AlgemeneWetOpHetBinnentreden.H01.Binnentreden
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H02.Ongevallen
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Raadpleging2026
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H03.Samenstelling

/-!
# Arbeidsomstandighedenwet, art. 24, 26 en 29a: de toezichthouder

Bron: BWBR0010346, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0010346/2026-07-01>

De gewone bevoegdheden van een toezichthouder staan in titel 5.2 van de Algemene wet bestuursrecht. Art. 24 voegt er een paar aan toe.

Art. 29b, over het openbaar maken van boetes en onderzoeken, geldt nog niet en heeft nog geen ingangsdatum. Het heeft hier geen regel.
-/

namespace Wetgeving.Arbeidsomstandighedenwet

/-! ## Wie houdt toezicht? (art. 24 lid 1 en 2) -/

/-- Een ambtenaar die met toezicht wordt belast (art. 24 lid 1 en 2). -/
@[artikel "24" 1, artikel "24" 2]
inductive Ambtenaar where
  /-- Lid 1: onder Onze Minister, zoals van de Arbeidsinspectie. -/
  | eigen
  /-- Lid 2: een andere ambtenaar, voor een aangewezen categorie van arbeid. `andereMinister`: hij valt onder een andere minister. -/
  | ander (andereMinister : Bool)
  deriving DecidableEq, Repr

/-- Het aanwijzingsbesluit (art. 24 lid 1 en 2). -/
@[artikel "24" 1, artikel "24" 2]
structure Aanwijzingsbesluit where
  ambtenaar : Ambtenaar
  doorOnzeMinister : Bool
  /-- Lid 2: samen met de minister onder wie de ambtenaar valt. -/
  samenMetAndereMinister : Bool := false
  inStaatscourant : Bool
  deriving DecidableEq, Repr

/-- Art. 24 lid 1 en 2: het besluit is goed genomen en meegedeeld. -/
@[artikel "24" 1, artikel "24" 2]
def Aanwijzingsbesluit.geldig (a : Aanwijzingsbesluit) : Bool :=
  a.doorOnzeMinister && a.inStaatscourant && (a.ambtenaar != .ander true || a.samenMetAndereMinister)

/-- Art. 24 met art. 5:11 Awb: toezichthouder krachtens deze wet. `belastMet`: over welke categorieën van arbeid zijn aanwijzing gaat. -/
@[artikel "24" 1, artikel "24" 2, artikel "1" 1]
def toezichthouder {Arbeid : Type} (a : Aanwijzingsbesluit) (belastMet : Arbeid → Bool) (over : Arbeid) : Bool :=
  Awb.art5_11_toezichthouder (some (.krachtensWettelijkVoorschrift a.geldig)) belastMet over

/-- **Een ambtenaar van een andere minister lenen kan niet zonder die minister.** -/
theorem toezichthouder_andereMinister {A : Type} (d s : Bool) (f : A → Bool) (x : A) : toezichthouder ⟨.ander true, d, false, s⟩ f x = false := by
  cases d <;> cases s <;> simp [toezichthouder, Awb.art5_11_toezichthouder, Aanwijzingsbesluit.geldig]

/-! ## Extra bevoegdheden (art. 24 lid 3, 4, 8 en 9) -/

/-- Art. 24 lid 3 met art. 5:15 Awb: mag hij deze plaats betreden? Een woning ook zonder toestemming, maar dan volgens de Algemene wet op het binnentreden. -/
@[artikel "24" 3]
def magBetreden (magUitoefenen toestemming : Bool) (woning : Option AlgemeneWetOpHetBinnentreden.Binnentreding) : Bool :=
  match woning with
  | none => Awb.art5_15_magBetreden magUitoefenen false toestemming
  | some b => Awb.art5_15_magBetreden magUitoefenen true toestemming ||
      AlgemeneWetOpHetBinnentreden.rechtmatigZonderToestemming { b with bevoegdheid := magUitoefenen }

/-- **"Zonder toestemming" betekent niet "zonder machtiging".** Art. 24 lid 3 geeft de bevoegdheid om binnen te treden, maar zonder machtiging en zonder acuut gevaar blijft de inspecteur bij een
naaiatelier in een woonhuis voor de deur staan. -/
theorem woning_machtigingNodig (b : AlgemeneWetOpHetBinnentreden.Binnentreding) (hm : b.machtiging = none) (ha : b.uitgezonderdAmbt = false) (hg : b.terstondWegensGevaar = false) (m : Bool) :
    magBetreden m false (some b) = false := by
  simp [magBetreden, Awb.art5_15_magBetreden, AlgemeneWetOpHetBinnentreden.rechtmatigZonderToestemming, AlgemeneWetOpHetBinnentreden.art2_machtigingInOrde, hm, ha, hg]

/-- Een bedrijfshal kan hij gewoon in, met of zonder instemming van de werkgever. -/
theorem bedrijfshal_altijd (t : Bool) : magBetreden true t none = true := by cases t <;> rfl

/-- Wat art. 24 een toezichthouder nog meer laat doen, of opdraagt (lid 4, 6, 8 en 9). -/
@[artikel "24" 4, artikel "24" 6, artikel "24" 8, artikel "24" 9]
inductive ExtraBevoegdheid where
  /-- Lid 4: "te allen tijde" een onderzoek naar een arbeidsongeval. -/
  | ongevalsonderzoek (o : Ongeval)
  /-- Lid 6: het burgerservicenummer gebruiken. -/
  | burgerservicenummer
  /-- Lid 8: iemand staande houden en zijn gegevens vragen, bij onderzoek naar een overtreding. -/
  | staandeHouden (onderzoekOvertreding : Bool)
  /-- Lid 9: vervoer op zee; `opZee`: arbeid in de territoriale zee of de economische zone, in een geval dat het besluit noemt. -/
  | vervoer (opZee : Bool)
  deriving DecidableEq, Repr

/-- Art. 24 lid 4, 6, 8 en 9: mag het? Bij lid 6 en 8 alleen als het redelijkerwijs nodig is voor zijn taak. -/
@[artikel "24" 4, artikel "24" 6, artikel "24" 8, artikel "24" 9]
def ExtraBevoegdheid.toegestaan (redelijkerwijsNodig : Bool) : ExtraBevoegdheid → Bool
  | .ongevalsonderzoek o => o.gebeurtenis.arbeidsongeval
  | .burgerservicenummer => redelijkerwijsNodig
  | .staandeHouden overtreding => overtreding && redelijkerwijsNodig
  | .vervoer opZee => opZee

/-- **Ook een licht ongeval dat niemand hoefde te melden, mag worden onderzocht.** De meldplicht (art. 9) begrenst het onderzoek niet. -/
theorem onderzoek_ookZonderMelding (v : Nat) (n : Bool) : let o : Ongeval := { gebeurtenis := ⟨true, true, true, false⟩, verzuim := v }
    o.melden = false ∧ (ExtraBevoegdheid.ongevalsonderzoek o).toegestaan n = true := ⟨rfl, rfl⟩

/-- Een willekeurige bezoeker hoeft zijn naam niet te geven als er geen overtreding wordt onderzocht. -/
theorem staandeHouden_overtreding (n : Bool) : (ExtraBevoegdheid.staandeHouden false).toegestaan n = false := rfl

/-- Art. 24 lid 10 en 11: gegevens over gezondheid mag hij verwerken bij het onderzoek naar een ongeval dat moest worden gemeld, en alleen door iemand met een geheimhoudingsplicht. -/
@[artikel "24" 10, artikel "24" 11]
def gezondheidsgegevensToezicht (o : Ongeval) (noodzakelijk geheimhoudingsplicht : Bool) : Bool := o.melden && noodzakelijk && geheimhoudingsplicht

vereist AVG art "9" lid 2 voor gezondheidsgegevensToezicht omdat "art. 24 lid 10: de uitzondering op het verbod, onder b"

/-- **Bij een licht ongeval blijft het medisch dossier dicht**: onderzoeken mag, medische gegevens gebruiken niet. -/
theorem lichtOngeval_dossierDicht (o : Ongeval) (h : o.melden = false) (n g : Bool) : gezondheidsgegevensToezicht o n g = false := by simp [gezondheidsgegevensToezicht, h]

/-! ## Rapport en verzoeken (art. 24 lid 4, 5 en 7) -/

/-- Wie een rapport van de toezichthouder krijgt (art. 24 lid 5). -/
@[artikel "24" 5]
inductive Rapportontvanger where
  | werkgever
  | medezeggenschapsorgaan
  /-- Betrokken bij een arbeidsongeval. -/
  | betrokkene
  | belanghebbendeWerknemers
  deriving DecidableEq, Repr

/-- Art. 24 lid 5: krijgt hij het rapport? Werknemers zonder ondernemingsraad of personeelsvertegenwoordiging noemt dit lid niet, anders dan bijvoorbeeld art. 14 lid 3. -/
@[artikel "24" 5]
def Rapportontvanger.krijgt (o : Onderneming) (ongeval : Bool) : Rapportontvanger → Bool
  | .werkgever => true
  | .medezeggenschapsorgaan => o.medezeggenschap
  | .betrokkene => ongeval
  | .belanghebbendeWerknemers => false

/-- **Zonder ondernemingsraad hoort het personeel niets van de uitkomst**, behalve het slachtoffer zelf: alleen de werkgever krijgt het rapport. -/
theorem rapport_zonderOrgaan (n : Nat) (r : Rapportontvanger) : r.krijgt ⟨false, n⟩ false = true ↔ r = .werkgever := by cases r <;> simp [Rapportontvanger.krijgt]

/-- Wie om een onderzoek vraagt (art. 24 lid 7). -/
@[artikel "24" 7]
inductive Onderzoeksverzoeker where
  | medezeggenschapsorgaan
  /-- Een vakbond met volledige rechtsbevoegdheid, die in de onderneming of bedrijfstak werkzaam is. -/
  | vereniging (v : WetOpDeOndernemingsraden.Werknemersvereniging)
  | werknemer
  deriving Repr

/-- Art. 24 lid 7: moet de toezichthouder zo spoedig mogelijk gehoor geven? -/
@[artikel "24" 7]
def Onderzoeksverzoeker.gehoorVerplicht : Onderzoeksverzoeker → Bool
  | .medezeggenschapsorgaan => true
  | .vereniging v => v.volledigRechtsbevoegd && v.statutairBelangenWerknemers && v.werkzaamInBedrijfstak
  | .werknemer => false

/-- **Een vakbond kan de inspectie eerder laten komen dan een ondernemingsraad laten kiezen.** Hier hoeft hij geen twee jaar te bestaan en geen leden in het bedrijf te hebben; wie een kandidatenlijst mag
indienen, kan dit dus ook. -/
theorem vakbond_onderzoek (v : WetOpDeOndernemingsraden.Werknemersvereniging) (d : Dag) (h : v.erkend d = true) : (Onderzoeksverzoeker.vereniging v).gehoorVerplicht = true := by
  simp only [WetOpDeOndernemingsraden.Werknemersvereniging.erkend, Bool.and_eq_true] at h
  simp [Onderzoeksverzoeker.gehoorVerplicht, h]

/-! ## Geheimhouding en uitwisseling (art. 26 en 29a) -/

/-- Art. 26: mag de toezichthouder de naam van een klager noemen? Aan zijn meerdere wel; aan anderen alleen als de klager schriftelijk geen bezwaar heeft. -/
@[artikel "26"]
def art26_magNoemen (aanMeerdere schriftelijkGeenBezwaar : Bool) : Bool := aanMeerdere || schriftelijkGeenBezwaar

/-- **De werkgever krijgt niet te horen wie er heeft geklaagd**, ook niet als de klager mondeling zei dat het mocht. -/
theorem klager_beschermd (schriftelijk : Bool) : art26_magNoemen false schriftelijk = schriftelijk := by cases schriftelijk <;> rfl

/-- De feiten bij het delen van gegevens tussen overheden (art. 29a lid 1, 2 en 4). -/
@[artikel "29a" 1, artikel "29a" 2, artikel "29a" 4]
structure Gegevensdeling where
  /-- Noodzakelijk voor uitvoering of toezicht, of voor de wettelijke taak van de ontvanger. -/
  noodzakelijk : Bool
  /-- Ten behoeve van een samenwerkingsverband van deze instanties. -/
  samenwerkingsverband : Bool
  /-- Lid 4: de persoonlijke levenssfeer wordt onevenredig geschaad (oordeel). -/
  onevenredigeInbreuk : Bool
  deriving DecidableEq, Repr

/-- Art. 29a lid 1, 2 en 4: gegevens worden gedeeld. -/
@[artikel "29a" 1, artikel "29a" 2, artikel "29a" 4]
def Gegevensdeling.delen (g : Gegevensdeling) : Bool := g.noodzakelijk && g.samenwerkingsverband && !g.onevenredigeInbreuk

/-- Privacy gaat voor, ook als de gegevens nodig zijn; en buiten een samenwerkingsverband geeft dit artikel geen grond. -/
theorem deling_privacy (n s : Bool) : (Gegevensdeling.mk n s true).delen = false ∧ (Gegevensdeling.mk n false s).delen = false := by simp [Gegevensdeling.delen]

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Een aanwijzing komt van Onze Minister en staat in de Staatscourant; alleen bij een ambtenaar van een andere minister tekent die mee. -/
theorem aanwijzingsbesluit_elkeEis (d s m : Bool) : (Aanwijzingsbesluit.mk .eigen d m s).geldig = (d && s) ∧ (Aanwijzingsbesluit.mk (.ander false) d m s).geldig = (d && s) ∧
    (Aanwijzingsbesluit.mk (.ander true) d m s).geldig = (d && s && m) := by cases d <;> cases s <;> cases m <;> decide

/-- Staande houden mag alleen bij onderzoek naar een overtreding en als het nodig is; een burgerservicenummer gebruiken ook alleen als het nodig is. -/
theorem extraBevoegdheid_elkeEis (o n z : Bool) : (ExtraBevoegdheid.staandeHouden o).toegestaan n = (o && n) ∧ ExtraBevoegdheid.burgerservicenummer.toegestaan n = n ∧ (ExtraBevoegdheid.vervoer z).toegestaan n = z := by
  cases o <;> cases n <;> cases z <;> decide

/-- Met een ernstig ongeval mag het medische dossier open, als dat nodig is en onder geheimhouding. -/
theorem dossier_elkeEis (n g : Bool) (o : Ongeval) (h : o.melden = true) : gezondheidsgegevensToezicht o n g = (n && g) := by cases n <;> cases g <;> simp [gezondheidsgegevensToezicht, h]

/-- De raad krijgt het rapport als hij er is, het slachtoffer bij een ongeval. -/
theorem rapport_wie (m a : Bool) (n : Nat) : [Rapportontvanger.werkgever, .medezeggenschapsorgaan, .betrokkene, .belanghebbendeWerknemers].map (·.krijgt ⟨m, n⟩ a) = [true, m, a, false] := by cases m <;> cases a <;> rfl

/-- Een club zonder notariële statuten, zonder het juiste doel of buiten de bedrijfstak kan geen onderzoek afdwingen; een losse werknemer ook niet. -/
theorem onderzoek_elkeEis (v : WetOpDeOndernemingsraden.Werknemersvereniging) (h : v.volledigRechtsbevoegd = false ∨ v.statutairBelangenWerknemers = false ∨ v.werkzaamInBedrijfstak = false) :
    (Onderzoeksverzoeker.vereniging v).gehoorVerplicht = false ∧ Onderzoeksverzoeker.werknemer.gehoorVerplicht = false := by
  rcases h with h | h | h <;> simp [Onderzoeksverzoeker.gehoorVerplicht, h]

/-- Gegevens die nodig zijn voor een samenwerkingsverband, worden gedeeld. -/
theorem deling_elkeEis (n s o : Bool) : (Gegevensdeling.mk n s o).delen = true ↔ n = true ∧ s = true ∧ o = false := by cases n <;> cases s <;> cases o <;> decide

/-- Met toestemming van de bewoner mag hij binnen, en met een geldige machtiging van de officier van justitie ook zonder; 's nachts is die gewone machtiging niet genoeg. -/
theorem woning_wanneerWel (t : Bool) : let b (minuut : Nat) : AlgemeneWetOpHetBinnentreden.Binnentreding :=
      { woning := 1, dag := 100, minuut, doel := .overig, bevoegdheid := false, machtiging := some ⟨.officierVanJustitie, 99, [1], true, false, false⟩ }
    magBetreden true t (some (b 600)) = true ∧ magBetreden true t (some (b 60)) = t ∧ magBetreden false t (some (b 600)) = false := by cases t <;> decide

end Wetgeving.Arbeidsomstandighedenwet
