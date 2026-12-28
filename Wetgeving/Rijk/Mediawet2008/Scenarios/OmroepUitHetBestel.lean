import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Termijnen
import Wetgeving.Rijk.Mediawet2008.H02.Afwikkeling
import Wetgeving.Rijk.Mediawet2008.Samenhang.AlgemeneWetBestuursrecht

/-!
# Scenario: een omroep moet uit het bestel, en de rechter zet dat stil

**Het verhaal.** Een omroepvereniging heeft sinds 2022 een voorlopige erkenning. De NPO geeft haar sancties en vraagt in 2023 om intrekking; de
staatssecretaris weigert. In september 2025 legt het Commissariaat voor de Media op één dag een boete en een last onder dwangsom op. Een jaar later
vindt het Commissariaat de bedrijfsvoering niet meer op orde en vraagt de NPO opnieuw om intrekking. Op 16 december 2026 trekt de minister de erkenning in per
1 januari 2027. Op 24 december schorst de voorzieningenrechter dat besluit. Op 8 januari 2027 is de volgende zitting.

**De vragen.** Welke gronden had de minister, en wat blijft daarvan over als de omroep gelijk heeft over de last onder dwangsom? Heeft de omroep op
1 januari nog een erkenning? En wat gebeurt er als de schorsing eindigt?

**De artikelen.** Art. 2.29, 2.33, 2.138a, 2.178, 7.12 en 9.14d1 Mediawet 2008; art. 3:4, 3:40, 4:8, 6:7, 6:16, 8:81 en 8:85 Awb.

**Dit is een echte zaak, en zij loopt nog.** Anders dan in andere scenario's zijn de feiten niet verzonnen. Stand: 28 december 2026. Wat de minister, het
Commissariaat of de NPO vindt, staat hier als hun oordeel; of het klopt, moet de rechter nog zeggen. Partijen en personen heten naar hun rol.

Bronnen:
* [het intrekkingsbesluit van 16 december 2026](https://www.tweedekamer.nl/downloads/document?id=2026D66947) (`besluit`);
* [de Kamerbrief daarbij](https://open.overheid.nl/details/baad961c-1904-4837-ac5f-f9a015288bf0);
* [de brief van het Commissariaat van 3 september 2026](https://www.cvdm.nl/nieuws/brief-commissariaat-aan-minister-ocw-over-intrekking-erkenning-on/);
* nieuws (`nieuws`): [NOS](https://nos.nl/artikel/2645567-ongehoord-nederland-behoudt-voorlopig-toch-uitzendlicentie-oordeelt-rechter) en
  [ANP bij WNL](https://wnl.tv/2026/12/28/rechtbank-schort-besluit-tot-intrekken-licentie-on-tijdelijk-op) over de schorsing,
  [TPO](https://tpo.nl/2026/12/23/ongehoord-nederland-boete-commissariaat-redactiestatuut/) over de boete van december.

## Uitbreiden

* **Er gebeurt iets nieuws?** Zet één regel onderaan `tijdlijn`. `toestand` rekent de gevolgen uit voor elke dag.
* **Past het in geen enkel `Feit`?** Voeg een constructor toe en zeg in `Feit.verwerk` wat hij verandert. Heeft het geen rechtsgevolg in dit model, neem dan `overig`.
* **Wat als?** Maak een variant van de tijdlijn, zoals onder "Hoe het verder kan gaan".

Nog open:
* de tekst van de uitspraak van 24 december; de looptijd van de schorsing en of er een zitting was, zijn daardoor onbekend;
* de uitspraak na de zitting van 8 januari, de beslissing op bezwaar en een eventueel beroep;
* of de omroep tijdens de schorsing ook zendtijd krijgt: dat hangt af van de plaatsingsbesluiten van de NPO;
* de bijdrage voor de afbouw (voorschot € 479.294) en de eindafrekening;
* de persvrijheid (art. 10 EVRM en art. 7 Grondwet) en de evenredigheid, waarover partijen het oneens zijn;
* het bezwaar tegen de boete van december 2026, de aangifte van het Commissariaat en de uitspraken over het ontslag van een bestuurder.
-/

namespace Wetgeving.Mediawet2008.Scenarios.OmroepUitHetBestel

/-! ## Gebeurtenissen -/

inductive Bron where
  | besluit | nieuws
  deriving DecidableEq, Repr

/-- Wat er kan gebeuren. -/
inductive Feit where
  | erkenningVerleend
  | sanctieNpo (promille : Option Nat)
  /-- De NPO trekt haar sancties van deze dagen in. -/
  | npoTrektIn (sancties : List Dag)
  | verzoekNpo (onvoldoendeSamenwerking : Bool)
  | verzoekAfgewezen
  | commissariaat (m : Maatregel) (o : List Overtreding)
  /-- Een oordeel over de organisatie, dat de minister overneemt. -/
  | oordeelOrganisatie (o : Organisatie)
  | intrekking (b : Intrekkingsbesluit)
  | bezwaar
  | schorsing
  /-- De schorsing loopt af of wordt niet verlengd. -/
  | schorsingEindigt
  /-- De intrekking is van tafel, door de minister zelf of door een rechter. -/
  | intrekkingVanTafel
  /-- Geen gevolg in dit model. -/
  | overig (wat : String)

structure Gebeurtenis where
  datum : Datum
  feit : Feit
  bron : Bron := .besluit

/-- De eerste dag van de erkenningperiode. -/
def begin_ : Dag := Datum.nr ⟨2022, 1, 1⟩

/-- De omroep zoals zij werd toegelaten. Alleen de organisatie is later betwist; de andere eisen zijn hier vervuld. Het ledental is het wettelijk
minimum, en geen feit over de omroep. -/
def omroep : Aspirant where
  vereniging := { volledigRechtsbevoegd := true, doelMediaAanbod := true, stroming := true, ledeninvloed := true, contributie := art2_24_minimumcontributie }
  leden := art2_26_minimumleden
  saldoReserve := 0
  onderscheidend := true
  ledenwervingInOrde := true
  verzorgingOpgedragen := true
  organisatie := {}

/-- Hoe het er juridisch voor staat. -/
structure Toestand where
  verleend : Bool := false
  dossier : Dossier := { begin_ := begin_, omroep := omroep }
  intrekking : Option Intrekkingsbesluit := none
  bezwaar : Bool := false
  schorsingen : List Schorsing := []

def Feit.verwerk (dag : Dag) (t : Toestand) : Feit → Toestand
  | .erkenningVerleend => { t with verleend := true }
  | .sanctieNpo p => { t with dossier := { t.dossier with npoSancties := t.dossier.npoSancties ++ [⟨dag, .onvoldoendeSamenwerking, p, none⟩] } }
  | .npoTrektIn ds => { t with dossier := { t.dossier with
      npoSancties := t.dossier.npoSancties.map fun s => if ds.contains s.dag then { s with ingetrokkenOp := some dag } else s } }
  | .verzoekNpo o => { t with dossier := { t.dossier with verzoek := some ⟨dag, o⟩ } }
  | .verzoekAfgewezen => { t with dossier := { t.dossier with verzoek := none } }
  | .commissariaat m o => { t with dossier := { t.dossier with commissariaat := t.dossier.commissariaat ++ [⟨dag, m, o, none⟩] } }
  | .oordeelOrganisatie o => { t with dossier := { t.dossier with omroep := { t.dossier.omroep with organisatie := o } } }
  | .intrekking b => { t with intrekking := some b }
  | .bezwaar => { t with bezwaar := true }
  | .schorsing => { t with schorsingen := t.schorsingen ++ [⟨dag, {}⟩] }
  | .schorsingEindigt => { t with schorsingen := t.schorsingen.map fun s =>
      { s with voorziening := { s.voorziening with bepaald := some (s.voorziening.bepaald.getD dag) } } }
  | .intrekkingVanTafel => { t with intrekking := none }
  | .overig _ => t

/-- De toestand aan het eind van een dag: alles wat tot en met die dag is gebeurd. -/
def toestand (verloop : List Gebeurtenis) (op : Datum) : Toestand :=
  (verloop.filter fun g => decide (g.datum.nr ≤ op.nr)).foldl (fun t g => g.feit.verwerk g.datum.nr t) {}

/-- De omroep heeft op deze dag een erkenning. -/
def isErkend (verloop : List Gebeurtenis) (op : Datum) : Bool :=
  let t := toestand verloop op
  t.verleend && erkend begin_ t.intrekking t.bezwaar t.schorsingen op.nr

/-- De gronden om in te trekken die er op deze dag zijn. -/
def gronden (l : Lezing) (verloop : List Gebeurtenis) (op : Datum) : List Intrekkingsgrond :=
  (toestand verloop op).dossier.gronden l op.nr

/-! ## De tijdlijn -/

private def norm (nummer : Nat) (lid : Option Nat := none) : Norm := ⟨⟨2, nummer, ' ', ' '⟩, lid, none⟩

/-- De boete van 18 september 2025: twee overtredingen. Eerst € 40.000, in bezwaar € 38.500. De eerste gaat over een bestuurder die meebesliste over
een familielid (art. 2.178 en 2.3 lid 5), de tweede over een presentator met een politieke functie (art. 2.3 lid 5 en 2.88). -/
def boete2025 : Feit := .commissariaat (.boete 38500) [.mediawet [norm 178, norm 3 (some 5)], .mediawet [norm 3 (some 5), norm 88]]

/-- De last van dezelfde dag: gevraagde financiële informatie niet volledig gegeven. € 3.000 per dag, hoogstens € 30.000. -/
def last2025 : Feit := .commissariaat (.lastOnderDwangsom 3000 30000) [.awb5_20]

/-- Het besluit van 16 december 2026. De omroep reageerde schriftelijk en op een hoorzitting. De minister vindt de intrekking evenredig; de omroep niet. -/
def intrekkingsbesluit : Intrekkingsbesluit where
  gronden := [.eisen, .tweeSancties, .samenwerking]
  bekendmaking := .toezending (Datum.nr ⟨2026, 12, 16⟩)
  ingang := some (Datum.nr ⟨2027, 1, 1⟩)
  gehoord := .naarKeuze
  afweging := { afgewogen := true, onevenredig := false }

/-- Wat er tot en met 28 december 2026 is gebeurd. Nieuwe gebeurtenissen komen onderaan. -/
def tijdlijn : List Gebeurtenis :=
  [⟨⟨2021, 7, 8⟩, .erkenningVerleend, .besluit⟩,
   ⟨⟨2022, 2, 22⟩, .overig "eerste uitzending", .besluit⟩,
   ⟨⟨2022, 7, 5⟩, .sanctieNpo none, .besluit⟩,
   ⟨⟨2022, 12, 20⟩, .sanctieNpo none, .besluit⟩,
   ⟨⟨2023, 4, 20⟩, .sanctieNpo (some 35), .besluit⟩,
   ⟨⟨2023, 4, 24⟩, .verzoekNpo true, .besluit⟩,
   ⟨⟨2023, 12, 19⟩, .verzoekAfgewezen, .besluit⟩,
   ⟨⟨2024, 3, 28⟩, .npoTrektIn [Datum.nr ⟨2022, 12, 20⟩, Datum.nr ⟨2023, 4, 20⟩], .besluit⟩,
   ⟨⟨2025, 5, 9⟩, .commissariaat .waarschuwing [.mediawet [norm 178]], .besluit⟩,
   ⟨⟨2025, 9, 18⟩, boete2025, .besluit⟩,
   ⟨⟨2025, 9, 18⟩, last2025, .besluit⟩,
   -- Advocaatkosten van een medewerker, € 32.533,88.
   ⟨⟨2026, 1, 20⟩, .commissariaat .terugvordering [.mediawet [norm 135]], .besluit⟩,
   ⟨⟨2026, 4, 24⟩, .commissariaat .waarschuwing [.mediawet [norm 88]], .besluit⟩,
   ⟨⟨2026, 5, 11⟩, .overig "kritisch rapport van de evaluatiecommissie (geen tweede evaluatie in de zin van art. 2.184 lid 3)", .besluit⟩,
   ⟨⟨2026, 5, 19⟩, .overig "beslissing op bezwaar: de boete wordt € 38.500", .besluit⟩,
   -- Een reis, € 10.072,75.
   ⟨⟨2026, 7, 9⟩, .commissariaat .terugvordering [.mediawet [norm 135]], .besluit⟩,
   ⟨⟨2026, 7, 31⟩, .overig "online uitzending met een fragment van een toespraak van Hitler; voor het Commissariaat het kantelpunt", .besluit⟩,
   ⟨⟨2026, 9, 3⟩, .oordeelOrganisatie { procesbeheersing := false, administratie := false }, .besluit⟩,
   ⟨⟨2026, 9, 7⟩, .verzoekNpo true, .besluit⟩,
   ⟨⟨2026, 9, 18⟩, .overig "de minister stuurt haar voornemen", .besluit⟩,
   ⟨⟨2026, 10, 30⟩, .overig "zienswijze van de omroep", .besluit⟩,
   ⟨⟨2026, 11, 11⟩, .overig "hoorzitting", .besluit⟩,
   -- € 140.000; de minister laat haar buiten het besluit.
   ⟨⟨2026, 12, 9⟩, .commissariaat (.boete 140000) [.mediawet [norm 88]], .nieuws⟩,
   ⟨⟨2026, 12, 16⟩, .intrekking intrekkingsbesluit, .besluit⟩,
   -- De dag van het bezwaar is niet bekend; het was er uiterlijk op de dag van de uitspraak.
   ⟨⟨2026, 12, 24⟩, .bezwaar, .nieuws⟩,
   ⟨⟨2026, 12, 24⟩, .schorsing, .nieuws⟩]

/-- De gebeurtenissen staan op volgorde. Dat moet, want `toestand` verwerkt ze van boven naar beneden. -/
def opVolgorde : List Gebeurtenis → Bool
  | a :: b :: rest => decide (a.datum.nr ≤ b.datum.nr) && opVolgorde (b :: rest)
  | _ => true

theorem tijdlijn_opVolgorde : opVolgorde tijdlijn = true := by decide +kernel

/-! ## Wat er tot nu toe uit volgt -/

/-- **2023: het kon, het hoefde niet.** Op de dag voor de weigering waren er twee gronden, geen van beide verplicht. In 2024 trok de NPO twee van haar drie
sancties in. Daarom steunt het verzoek van 2026 alleen nog op de samenwerking. -/
theorem verzoek2023 :
    gronden .soort tijdlijn ⟨2023, 12, 18⟩ = [.npoSancties, .samenwerking] ∧
    (gronden .soort tijdlijn ⟨2023, 12, 18⟩).any (·.verplicht) = false ∧
    gronden .soort tijdlijn ⟨2023, 12, 19⟩ = [] ∧
    gronden .grondslag tijdlijn ⟨2026, 9, 7⟩ = [.eisen, .samenwerking] := by decide +kernel

/-- **Het geschil over de last onder dwangsom.** Volgens de minister ontstond op 18 september 2025 een grond om in te trekken; volgens de omroep niet, omdat
de last op de Awb steunt. De boete van december 2026 lost dat niet op: zij kwam meer dan een jaar na de eerste. Telt elke beboete overtreding apart,
dan is de boete van 2025 op zichzelf genoeg, ook in de lezing van de omroep. -/
theorem geschilLastOnderDwangsom :
    gronden .soort tijdlijn ⟨2025, 9, 18⟩ = [.tweeSancties] ∧ gronden .grondslag tijdlijn ⟨2025, 9, 18⟩ = [] ∧
    Intrekkingsgrond.tweeSancties ∉ gronden .grondslag tijdlijn ⟨2026, 12, 28⟩ ∧
    (toestand tijdlijn ⟨2025, 9, 18⟩).dossier.lid2PerOvertreding .grondslag (Datum.nr ⟨2025, 9, 18⟩) = true := by decide +kernel

/-- Het besluit houdt stand volgens de oordelen van de minister, met deze lezing. -/
def houdtStand (l : Lezing) (b : Intrekkingsbesluit) : Bool :=
  b.houdtStand l (toestand tijdlijn ⟨2026, 12, 16⟩).dossier (Datum.nr ⟨2026, 12, 16⟩)

/-- Wat de rechter nog moet beoordelen: de afweging kan onevenredig zijn, en de bedrijfsvoering kan wel op orde zijn. -/
def onevenredig : Intrekkingsbesluit := { intrekkingsbesluit with afweging := { afgewogen := true, onevenredig := true } }
def bedrijfsvoeringTochInOrde : List Gebeurtenis := tijdlijn ++ [⟨⟨2026, 12, 28⟩, .oordeelOrganisatie {}, .nieuws⟩]

/-- **Waar het op aankomt.** Met de oordelen van de minister houdt het besluit in beide lezingen stand: de last onder dwangsom beslist de zaak dus niet.
Ook een onevenredige afweging is dan niet genoeg, want bij een gebrekkige bedrijfsvoering moet de minister intrekken. Pas als de bedrijfsvoering toch op orde is
én de afweging onevenredig, valt het besluit. -/
theorem waarHetOpAankomt :
    houdtStand .soort intrekkingsbesluit = true ∧ houdtStand .grondslag intrekkingsbesluit = true ∧ houdtStand .soort onevenredig = true ∧
    (let d := (toestand bedrijfsvoeringTochInOrde ⟨2026, 12, 28⟩).dossier
     let op := Datum.nr ⟨2026, 12, 28⟩
     intrekkingsbesluit.houdtStand .grondslag d op = true ∧ onevenredig.houdtStand .soort d op = false) := by decide +kernel

/-- **Op 1 januari 2027 heeft de omroep nog een erkenning, maar alleen door de schorsing.** Zonder die uitspraak was zij die dag weg, ook met bezwaar.
De erkenning loopt nog tot en met 31 december 2028, dankzij de verlenging van 2025; zonder die wet was zij op 31 december 2026 vanzelf geëindigd.
De rechter kon ingrijpen omdat er bezwaar was en hij spoed aannam. Bezwaar maken kan tot en met 27 januari 2027. -/
theorem uitkomst :
    gronden .soort tijdlijn ⟨2026, 12, 16⟩ = [.eisen, .tweeSancties, .samenwerking] ∧
    isErkend tijdlijn ⟨2026, 12, 31⟩ = true ∧ isErkend tijdlijn ⟨2027, 1, 1⟩ = true ∧
    (let zonderSchorsing := tijdlijn.filter fun g => match g.feit with | .schorsing => false | _ => true
     isErkend zonderSchorsing ⟨2026, 12, 31⟩ = true ∧ isErkend zonderSchorsing ⟨2027, 1, 1⟩ = false) ∧
    isErkend tijdlijn ⟨2028, 12, 31⟩ = true ∧ isErkend tijdlijn ⟨2029, 1, 1⟩ = false ∧
    art2_29_laatsteDag begin_ = Datum.nr ⟨2026, 12, 31⟩ ∧
    Awb.art8_81_kanTreffen (some .bezwaar) .indiener true = true ∧
    Awb.art6_8_laatsteDag intrekkingsbesluit.bekendmaking.dag = some (Datum.nr ⟨2027, 1, 27⟩) := by decide +kernel

/-! ## Hoe het verder kan gaan

Deze varianten zijn verzonnen, ook de datums. Vervang ze door een regel in `tijdlijn` zodra bekend is hoe het afloopt. -/

/-- De rechter verlengt de schorsing niet, en doet uitspraak op vrijdag 15 januari 2027. -/
def geenNieuweSchorsing : List Gebeurtenis := tijdlijn ++ [⟨⟨2027, 1, 15⟩, .schorsingEindigt, .nieuws⟩]

/-- Zo ook, maar in mei valt de intrekking alsnog weg, bijvoorbeeld bij de beslissing op bezwaar. -/
def laterVanTafel : List Gebeurtenis := geenNieuweSchorsing ++ [⟨⟨2027, 5, 3⟩, .intrekkingVanTafel, .nieuws⟩]

/-- **Zonder nieuwe schorsing is de erkenning op de dag van de uitspraak weg**; een nieuw besluit van de minister is niet nodig. Valt de intrekking later weg, dan is
de erkenning er weer. Intussen moest de omroep wel afbouwen: dat verklaart waarom een schorsing er voor haar toe doet. -/
theorem vervolg :
    isErkend geenNieuweSchorsing ⟨2027, 1, 14⟩ = true ∧ isErkend geenNieuweSchorsing ⟨2027, 1, 15⟩ = false ∧
    isErkend laterVanTafel ⟨2027, 5, 2⟩ = false ∧ isErkend laterVanTafel ⟨2027, 5, 3⟩ = true := by decide +kernel

/-- **De afwikkeling, als de intrekking per 1 januari 2027 was doorgegaan.** De eindafrekening moet er dan uiterlijk op 30 april 2027 zijn, en tot en met 31 december
2029 mag de omroep haar programma, naam en format nergens anders gebruiken. De afbouwkosten kunnen uit de algemene mediareserve komen. -/
theorem afwikkeling :
    ({ ingetrokken := true } : Uittreding).afwikkelen = true ∧
    art2_138a_eindafrekeningUiterlijk (Datum.nr ⟨2026, 12, 31⟩) = some (Datum.nr ⟨2027, 4, 30⟩) ∧
    art2_138a_lid3_omroepMagGebruiken (Datum.nr ⟨2026, 12, 31⟩) (Datum.nr ⟨2029, 12, 31⟩) false = false ∧
    art2_138a_lid3_omroepMagGebruiken (Datum.nr ⟨2026, 12, 31⟩) (Datum.nr ⟨2030, 1, 1⟩) false = true ∧
    (Reservedoel.reorganisatie true).toegestaan = true := by decide +kernel

end Wetgeving.Mediawet2008.Scenarios.OmroepUitHetBestel
