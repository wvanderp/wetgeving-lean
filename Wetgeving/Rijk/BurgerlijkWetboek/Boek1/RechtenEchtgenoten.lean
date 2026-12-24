import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Basis.Verwijzing
import Basis.Kalender

/-!
# Burgerlijk Wetboek Boek 1, titel 6: rechten en verplichtingen van echtgenoten (art. 1:81–1:92a)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>

Bedragen zijn in hele eurocenten. Deze titel geldt ook voor geregistreerde partners (art. 1:80b), niet voor wie van tafel en bed gescheiden is (art. 1:92a).
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Hoe het met de relatie staat. -/
@[artikel "1:92a"]
inductive Relatie where
  | gehuwd
  | geregistreerd
  | tafelEnBedGescheiden
  | geeindigd
  deriving DecidableEq, Repr

/-- Art. 1:80b en 1:92a: geldt titel 6? -/
@[artikel "1:92a"]
def Relatie.titel6 : Relatie → Bool
  | .gehuwd | .geregistreerd => true
  | _ => false

/-- De plichten van art. 1:81–1:83. -/
@[artikel "1:81", artikel "1:82", artikel "1:83"]
inductive Echtgenotenplicht where
  | getrouwheidHulpEnBijstand
  | hetNodigeVerschaffen
  /-- Art. 1:82: verzorgen en opvoeden van de minderjarige kinderen in het gezin, en de kosten dragen; ook van stiefkinderen. -/
  | kinderenInHetGezin
  /-- Art. 1:83: desgevraagd, over bestuur, goederen en schulden. -/
  | inlichtingen
  deriving DecidableEq, Repr

@[artikel "1:81", artikel "1:82", artikel "1:83"]
def Echtgenotenplicht.geldt (r : Relatie) (_p : Echtgenotenplicht) : Bool := r.titel6

/-! ## De kosten van de huishouding (art. 1:84) -/

/-- Verdeel `rest` over twee bedragen naar evenredigheid; is er te weinig, dan gaat alles op. De afronding (naar beneden bij de eerste) komt voor rekening van de tweede. -/
def naarEvenredigheid (rest a b : Nat) : Nat × Nat :=
  if a + b ≤ rest then (a, b) else (rest * a / (a + b), rest - rest * a / (a + b))

theorem naarEvenredigheid_som (rest a b : Nat) : (naarEvenredigheid rest a b).1 + (naarEvenredigheid rest a b).2 = min rest (a + b) := by
  unfold naarEvenredigheid
  split
  · simp; omega
  · have : rest * a / (a + b) ≤ rest := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_add_right a b))
    simp; omega

/-- Wat er is om de huishouding van te betalen. -/
@[artikel "1:84" 1]
structure Draagkracht where
  gemeenInkomen : Nat := 0
  eigenInkomen : Nat × Nat
  gemeenVermogen : Nat := 0
  eigenVermogen : Nat × Nat := (0, 0)
  deriving DecidableEq, Repr

/-- Wat uit elke bron komt. -/
structure Kostenverdeling where
  uitGemeenInkomen : Nat
  uitEigenInkomen : Nat × Nat
  uitGemeenVermogen : Nat
  uitEigenVermogen : Nat × Nat
  deriving DecidableEq, Repr

/-- **Art. 1:84 lid 1: de volgorde**: gemeenschappelijk inkomen, eigen inkomens naar evenredigheid, gemeenschappelijk vermogen, eigen vermogens naar evenredigheid. -/
@[artikel "1:84" 1, artikel "1:84" 2]
def Draagkracht.verdeel (d : Draagkracht) (kosten : Nat) : Kostenverdeling :=
  let a := min kosten d.gemeenInkomen
  let b := naarEvenredigheid (kosten - a) d.eigenInkomen.1 d.eigenInkomen.2
  let r := kosten - a - (b.1 + b.2)
  let c := min r d.gemeenVermogen
  ⟨a, b, c, naarEvenredigheid (r - c) d.eigenVermogen.1 d.eigenVermogen.2⟩

def Kostenverdeling.totaal (k : Kostenverdeling) : Nat :=
  k.uitGemeenInkomen + (k.uitEigenInkomen.1 + k.uitEigenInkomen.2) + k.uitGemeenVermogen + (k.uitEigenVermogen.1 + k.uitEigenVermogen.2)

/-- **Er wordt nooit te veel verdeeld, en alles is gedekt zolang er ergens geld is.** -/
theorem art1_84_totaal (d : Draagkracht) (k : Nat) :
    (d.verdeel k).totaal = min k (d.gemeenInkomen + (d.eigenInkomen.1 + d.eigenInkomen.2) + d.gemeenVermogen + (d.eigenVermogen.1 + d.eigenVermogen.2)) := by
  simp only [Draagkracht.verdeel, Kostenverdeling.totaal, naarEvenredigheid_som]
  omega

/-- **Vermogen blijft buiten schot zolang de inkomens genoeg zijn**: wie rijk is maar niets verdient, betaalt niet mee. -/
theorem art1_84_inkomenEerst (d : Draagkracht) (k : Nat) (h : k ≤ d.gemeenInkomen + (d.eigenInkomen.1 + d.eigenInkomen.2)) :
    (d.verdeel k).uitGemeenVermogen = 0 ∧ (d.verdeel k).uitEigenVermogen.1 + (d.verdeel k).uitEigenVermogen.2 = 0 := by
  simp only [Draagkracht.verdeel, naarEvenredigheid_som]
  omega

/-- Inkomens van € 3000 en € 1000 en kosten van € 2000: € 1500 en € 500. -/
example : ({ eigenInkomen := (300000, 100000) } : Draagkracht).verdeel 200000 = ⟨0, (150000, 50000), 0, (0, 0)⟩ := by decide

/-- Art. 1:84 lid 1 slot, 3, 4 en 5: van de verdeling wordt afgeweken bij bijzondere omstandigheden of een schriftelijke overeenkomst; de rechtbank beslist geschillen en kan een regeling later
wijzigen bij veranderde omstandigheden. -/
@[artikel "1:84" 1, artikel "1:84" 3, artikel "1:84" 4, artikel "1:84" 5]
def art1_84_wettelijkeVerdeling (bijzondereOmstandigheden schriftelijkAfgeweken : Bool) : Bool := !bijzondereOmstandigheden && !schriftelijkAfgeweken

/-! ## Aansprakelijkheid tegenover derden (art. 1:85 en 1:86) -/

/-- Een ontheffing van de aansprakelijkheid door de rechtbank (art. 1:86). -/
@[artikel "1:86" 1, artikel "1:86" 3, artikel "1:86" 4]
structure Ontheffing86 where
  ingeschreven : Option Dag
  /-- Lid 4: ook bekend te maken in dagbladen; de dag waarop dat gebeurde. -/
  bekendmaking : Option (Option Dag) := none
  deriving DecidableEq, Repr

/-- Art. 1:86 lid 3 en 4: werkt de ontheffing op dag `op` tegen een derde? Wie haar kende altijd; anders na veertien dagen inschrijving en, als dat was bevolen, na de bekendmaking. -/
@[artikel "1:86" 2, artikel "1:86" 3, artikel "1:86" 4]
def Ontheffing86.werktTegen (o : Ontheffing86) (derdeOnkundig : Bool) (op : Dag) : Bool :=
  !derdeOnkundig || (o.ingeschreven.any (fun d => decide (d + 14 < op)) && o.bekendmaking.all fun b => b.any fun d => decide (d ≤ op))

/-- Art. 1:85: beide echtgenoten zijn elk voor het geheel aansprakelijk voor gewone huishoudelijke schulden, ook uit de arbeidsovereenkomst met huishoudelijk personeel, tenzij een ontheffing werkt. -/
@[artikel "1:85", artikel "1:86" 1]
def art1_85_aansprakelijk (r : Relatie) (gewoneGangHuishouding : Bool) (ontheffing : Option Ontheffing86) (derdeOnkundig : Bool) (op : Dag) : Bool :=
  r.titel6 && gewoneGangHuishouding && !ontheffing.any (·.werktTegen derdeOnkundig op)

/-- Zonder inschrijving helpt een ontheffing niet tegen een winkelier die er niets van wist. -/
theorem art1_86_ongeregistreerd (b : Option (Option Dag)) (op : Dag) : art1_85_aansprakelijk .gehuwd true (some ⟨none, b⟩) true op = true := by
  simp [art1_85_aansprakelijk, Relatie.titel6, Ontheffing86.werktTegen]

/-! ## Vergoedingsrechten (art. 1:87) -/

/-- Vermogen van de ene echtgenoot dat in een goed van de andere is gaan zitten. -/
@[artikel "1:87" 1, artikel "1:87" 2, artikel "1:87" 3]
structure Vergoedingsrecht where
  /-- Bedrag uit het vermogen van de ander. -/
  bijdrage : Nat
  /-- De hele tegenprestatie bij verkrijging (lid 2 a), of de waarde van het goed bij de aflossing (lid 2 b). -/
  geheel : Nat
  /-- De waarde bij voldoening van de vergoeding; na vervreemding zonder vervanging de waarde van toen (lid 3 c). -/
  waarde : Nat
  metToestemming : Bool := true
  /-- Lid 3 b: naar zijn aard bestemd om te worden verbruikt. -/
  verbruikbaar : Bool := false
  deriving DecidableEq, Repr

/-- **Art. 1:87 lid 2 en 3: de vergoeding deelt in winst en verlies.** Zonder toestemming is zij minstens het nominale bedrag; bij verbruikbare goederen altijd precies dat. Is de vergoeding niet nauwkeurig
vast te stellen, dan wordt zij geschat (lid 5). -/
@[artikel "1:87" 1, artikel "1:87" 2, artikel "1:87" 3, artikel "1:87" 5]
def Vergoedingsrecht.vergoeding (v : Vergoedingsrecht) : Nat :=
  let deel := v.waarde * v.bijdrage / v.geheel
  if v.verbruikbaar then v.bijdrage else if v.metToestemming then deel else max deel v.bijdrage

/-- Art. 1:87 lid 4: echtgenoten kunnen anders afspreken, en er is niets verschuldigd als de betaling een verplichting van de betaler zelf nakwam. -/
@[artikel "1:87" 4]
def art1_87_verschuldigd (v : Vergoedingsrecht) (afspraak : Option Nat) (nakomingEigenVerbintenis : Bool) : Nat :=
  if nakomingEigenVerbintenis then 0 else afspraak.getD v.vergoeding

/-- **Wie zonder toestemming andermans geld gebruikt, draagt het verlies zelf.** -/
theorem art1_87_zonderToestemming (v : Vergoedingsrecht) (h : v.metToestemming = false) : v.bijdrage ≤ v.vergoeding := by
  unfold Vergoedingsrecht.vergoeding
  simp only [h]
  split <;> simp <;> omega

/-- Een bijdrage van € 100.000 aan een huis van € 400.000: bij een waarde van € 600.000 € 150.000 terug, bij € 300.000 € 75.000, maar zonder toestemming € 100.000. -/
example : (⟨100000, 400000, 600000, true, false⟩ : Vergoedingsrecht).vergoeding = 150000 ∧ (⟨100000, 400000, 300000, true, false⟩ : Vergoedingsrecht).vergoeding = 75000 ∧
    (⟨100000, 400000, 300000, false, false⟩ : Vergoedingsrecht).vergoeding = 100000 := by decide

/-! ## Toestemming (art. 1:88 en 1:89) -/

/-- Een rechtshandeling van een echtgenoot (art. 1:88 lid 1). -/
@[artikel "1:88" 1, artikel "1:88" 4, artikel "1:88" 5]
inductive Handeling88 where
  /-- a: verkoop, bezwaring, ingebruikgeving of einde van het gebruik van de samen, of door de ander alleen, bewoonde woning of van de inboedel. -/
  | woningOfInboedel (bewoondDoorBeidenOfAnder : Bool)
  /-- b: een gift. `pasNaOverlijden`: lid 4, uit te voeren na de dood van de gever; `verzekeringBegunstiging`: lid 4, een begunstiging die al tijdens het leven kan worden aanvaard. -/
  | gift (gebruikelijkEnNietBovenmatig pasNaOverlijden verzekeringBegunstiging : Bool)
  /-- c: borg, hoofdelijk medeschuldenaar, sterkmaking of zekerheid voor een ander. `dga`: lid 5, als bestuurder die alleen of met medebestuurders de meerderheid van de aandelen houdt, voor de normale
  uitoefening van het bedrijf van de NV of BV. -/
  | borgtocht (normaalVoorEigenBedrijf dga : Bool)
  /-- d: goederenkrediet (art. 7:84). -/
  | goederenkrediet (hoofdzakelijkVoorEigenBedrijf : Bool)
  | andere
  deriving DecidableEq, Repr

/-- Art. 1:88 lid 1, 2, 4 en 5: is de toestemming van de andere echtgenoot nodig? Niet als de handeling een plicht is uit de wet of uit een eerdere, goedgekeurde handeling. -/
@[artikel "1:88" 1, artikel "1:88" 2, artikel "1:88" 4, artikel "1:88" 5]
def Handeling88.toestemmingNodig (r : Relatie) (verplicht : Bool) (h : Handeling88) : Bool :=
  r.titel6 && !verplicht && match h with
    | .woningOfInboedel b => b
    | .gift gebruikelijk naDood verzekering => !gebruikelijk && (!naDood || verzekering)
    | .borgtocht normaal dga => !normaal && !dga
    | .goederenkrediet eigenBedrijf => !eigenBedrijf
    | .andere => false

/-- Art. 1:88 lid 3 en 6: is de toestemming er? Schriftelijk of elektronisch als de wet voor de handeling een vorm eist; de rechtbank kan haar vervangen. Lid 7: dit geldt voor wie een echtgenoot met gewone
verblijfplaats in Nederland heeft, welk huwelijksvermogensrecht ook geldt. -/
@[artikel "1:88" 3, artikel "1:88" 6, artikel "1:88" 7]
def art1_88_toestemmingGegeven (gegeven schriftelijkOfElektronisch wetEistVorm rechtbankBeslist : Bool) : Bool :=
  rechtbankBeslist || (gegeven && (!wetEistVorm || schriftelijkOfElektronisch))

/-- Art. 1:89 lid 1 en 2: kan de andere echtgenoot vernietigen? Een wederpartij te goeder trouw is beschermd, behalve wie een gift kreeg. De echtgenoot die zelf handelde kan het nooit. -/
@[artikel "1:89" 1, artikel "1:89" 2]
def art1_89_vernietigbaar (r : Relatie) (verplicht toestemming wederpartijTeGoederTrouw doorAndereEchtgenoot : Bool) (h : Handeling88) : Bool :=
  doorAndereEchtgenoot && h.toestemmingNodig r verplicht && !toestemming && (!wederpartijTeGoederTrouw || (match h with | .gift .. => true | _ => false))

/-- **Goede trouw redt de koper van het huis, niet de ontvanger van een grote gift.** -/
theorem art1_89_gift :
    art1_89_vernietigbaar .gehuwd false false true true (.woningOfInboedel true) = false ∧
      art1_89_vernietigbaar .gehuwd false false true true (.gift false false false) = true := by decide

/-- **De bescherming geldt niet meer na een scheiding, ook niet na een scheiding van tafel en bed.** -/
theorem art1_88_alleenPartners (h : Handeling88) (v : Bool) : h.toestemmingNodig .geeindigd v = false ∧ h.toestemmingNodig .tafelEnBedGescheiden v = false := by
  simp [Handeling88.toestemmingNodig, Relatie.titel6]

/-- Art. 1:89 lid 3, 4 en 5: het recht om te vernietigen overleeft het einde van het huwelijk, de verklaring hoeft niet ook aan de handelende echtgenoot te gaan en wie vernietigt kan ook de vorderingen daaruit
instellen. Hoe hij vernietigt, regelen art. 3:49–3:55 (`art1_89_poging`). -/
@[artikel "1:89" 3, artikel "1:89" 4, artikel "1:89" 5]
def art1_89_blijftBestaan (ontstaanVoorEinde : Bool) (_huwelijkVoorbij : Bool) : Bool := ontstaanVoorEinde

/-- De vernietiging van art. 1:89 als poging in de zin van Boek 3: een andere grond (art. 3:52 lid 1 onder d), waarvan de drie jaar beginnen als de echtgenoot kan vernietigen, dus als hij van de handeling weet. -/
@[artikel "1:89" 1]
def art1_89_poging (weg : Vernietigingsweg) (bekendMetHandeling : Option Dag) (op : Dag) : Vernietigingspoging := { weg := weg, grond := .andere bekendMetHandeling, op := op }

/-- **Wie drie jaar wacht nadat hij van de borgtocht van zijn echtgenoot hoorde, kan niet meer vernietigen, maar zich nog wel verweren als de bank komt.** -/
theorem art1_89_naDrieJaar : (art1_89_poging (.verklaring true) (some (Datum.nr ⟨2020, 5, 1⟩)) (Datum.nr ⟨2024, 2, 9⟩)).slaagt = false ∧
    (art1_89_poging .verweer (some (Datum.nr ⟨2020, 5, 1⟩)) (Datum.nr ⟨2024, 2, 9⟩)).slaagt = true := by decide +kernel

/-- Echtgenoten en geregistreerde partners tellen voor de verlenging van de verjaring (art. 3:321 lid 1 onder a en g) precies zolang titel 6 voor hen geldt: niet na een scheiding van tafel en bed. -/
@[artikel "3:321" 1]
def Relatie.verlengtVerjaring (r : Relatie) : Bool := r.titel6

/-! ## Bestuur (art. 1:90–1:92) -/

/-- Wat besturen omvat (art. 1:90 lid 2). -/
@[artikel "1:90" 2]
inductive Bestuursbevoegdheid where
  | beschikken
  | beheren
  | feitelijkHandelen
  deriving DecidableEq, Repr

/-- Art. 1:91 lid 1: wanneer de rechtbank het bestuur aan de andere echtgenoot kan geven: onmogelijkheid, of ernstig tekortschieten bij goederen van de gemeenschap. Voor de eigen goederen is tekortschieten geen
grond. Lid 2 en 3: inschrijving en bekendmaking als bij art. 1:86, beiden opgeroepen. Lid 4: de nieuwe bestuurder vertegenwoordigt de ander ook bij andere handelingen over die goederen. -/
@[artikel "1:91" 1, artikel "1:91" 2, artikel "1:91" 3, artikel "1:91" 4]
def art1_91_kanOpdragen (verzoekAndereEchtgenoot onmogelijkheid ernstigTekort goedVanGemeenschap : Bool) : Bool :=
  verzoekAndereEchtgenoot && (onmogelijkheid || (ernstigTekort && goedVanGemeenschap))

/-- Art. 1:90 lid 1: een echtgenoot bestuurt zijn eigen goederen; over de gemeenschap gaat art. 1:97. `overgedragen`: art. 1:91. Wie het bestuur overlaat aan de ander, valt onder de regels van opdracht (lid 3,
Boek 7). Een besturende echtgenoot kan toetreden tot een handeling van de ander (lid 4). -/
@[artikel "1:90" 1, artikel "1:90" 3, artikel "1:90" 4, artikel "1:91" 1]
def art1_90_bestuurtEigenGoed (isEigenaar overgedragenAanAnder : Bool) : Bool := isEigenaar != overgedragenAanAnder

/-- Art. 1:92 lid 1: een derde die niet kan weten wie bestuurt, mag afgaan op wie de roerende zaak of het toonderpapier heeft. -/
@[artikel "1:92" 1]
def art1_92_magBevoegdAchten (roerendGeenRegistergoedOfToonder kenbaarWieBestuurt heeftOnderZich : Bool) : Bool :=
  roerendGeenRegistergoedOfToonder && !kenbaarWieBestuurt && heeftOnderZich

/-- Art. 1:92 lid 2: wie door een handeling van zijn echtgenoot is gestoord, moet zich binnen een redelijke termijn verzetten, en ook binnen een redelijke termijn die de derde stelt. -/
@[artikel "1:92" 2]
def art1_92_lid2_beeindigen (verzetBinnenRedelijkeTermijn : Bool) (gesteldeTermijnGebruikt : Option Bool) : Bool :=
  verzetBinnenRedelijkeTermijn && gesteldeTermijnGebruikt.getD true

/-- Art. 1:92 lid 3: tegen een derde helpt het argument niet dat de vergoedingsvordering tussen echtgenoten nog niet opeisbaar is. -/
@[artikel "1:92" 3]
def art1_92_lid3_tegenwerpen (vergoedingTussenEchtgenoten : Bool) : Bool := !vergoedingTussenEchtgenoten

end Wetgeving.BurgerlijkWetboek
