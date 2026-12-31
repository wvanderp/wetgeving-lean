import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Beperkingengebied
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Evenementen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Standplaatsen
import Wetgeving.Rijk.Gemeentewet.H10.College
import Wetgeving.Rijk.Omgevingsbesluit.H02.GemeentelijkeRegels
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Omgevingswet
import Wetgeving.Rijk.Omgevingswet.H10.Gedoogplichten
import Wetgeving.Gemeente.Nissewaard.TelecommunicatieverordeningNissewaard.H01.Werkzaamheden
import Wetgeving.Rijk.Telecommunicatiewet.H05.Kabels
import Wetgeving.Provincie.ZuidHolland.VerordeningNautischBeheerZuidHolland2022.H01.NautischBeheer
import Wetgeving.Rijk.Wegenwet.H04.Onderhoud
import Wetgeving.Gemeente.Nissewaard.NadereRegelsOpenbarePlaats.H01.Laadsnoer
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.GevaarEnVernieling
import Wetgeving.Rijk.Wegenverkeerswet1994.H02.Verkeersgedrag
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H15.Overgang

/-!
# Hoofdstuk 2, afdeling 2 — Bruikbaarheid, uiterlijk aanzien en veilig gebruik van de
# openbare plaats (2:10–2:23)

Brontekst: `bron/tekst/H2.md`. Geformaliseerd: 2:10, 2:11, 2:12, 2:14, 2:15, 2:16, 2:17, 2:19,
2:21, 2:23. De artikelen 2:10a, 2:10b, 2:18, 2:19a, 2:20 en 2:22 hebben alleen de tekst
"(vervallen)" (zie BEVINDINGEN_H2.md); 2:13 is vervallen.
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving.APVNissewaard2020

/-! ## APV 2:10 Voorwerpen op of aan een openbare plaats -/

/-- APV 2:10 lid 4: de categorieën voorwerpen a tot en met g. -/
@[artikel "2:10" 4]
inductive Art2_10_Categorie where
  | terras | uitstalling | bouwobject | container | reclamebord | plantenbakOfBank
  /-- g: nader door het college aan te wijzen voorwerpen. -/
  | aangewezenVoorwerp
  deriving DecidableEq, Repr

/-- Een besluit van het college over 2:10 lid 4 en 5: nadere regels voor een categorie, of (onderdeel g)
de aanwijzing van een voorwerp. Nissewaard had op 9 februari 2024 geen van beide
(`Wetgeving/Gemeente/Nissewaard/NadereRegelsOpenbarePlaats`); zulke besluiten zijn daarom invoer. -/
@[artikel "2:10"]
structure Art2_10_NadereRegel where
  looptijd : Wetgeving.Looptijd
  /-- De categorie van lid 4 waarvoor de regel geldt. -/
  categorie : Art2_10_Categorie
  /-- In dit geval is de regel nageleefd. -/
  nageleefd : Bool
  deriving DecidableEq, Repr

/-- Waarvoor een openbare plaats (anders dan volgens de publieke functie) gebruikt wordt.
De categorieën komen uit lid 3 en lid 4. Of iets een evenement, standplaats of terras is, beslist het
artikel waarnaar 2:10 verwijst. -/
@[artikel "2:10"]
inductive Art2_10_Gebruik where
  /-- Lid 3 a: een activiteit die een evenement als bedoeld in 2:24 kan zijn. -/
  | activiteit (a : Art2_24_Activiteit)
  /-- Lid 3 b: een verkoopactiviteit die een standplaats als bedoeld in 5:17 kan zijn. -/
  | verkoop (a : H5.Verkoopactiviteit)
  /-- Lid 3 c: voorwerpen of stoffen waarop gedachten of gevoelens worden geopenbaard. -/
  | meningsuiting
  /-- Lid 4 a: een terras "als bedoeld in artikel 2:27, tweede lid" (de definitie staat in
  2:27 lid 1 onder b; zie BEVINDINGEN_H2.md), met de drie kenmerken daarvan. -/
  | terras (buitenBeslotenRuimte zitOfStaGelegenheid tegenVergoeding : Bool)
  /-- Lid 4 b. -/
  | uitstalling
  /-- Lid 4 c (meldingsplicht). -/
  | bouwobject
  /-- Lid 4 d (meldingsplicht). -/
  | container
  /-- Lid 4 e. -/
  | reclamebord
  /-- Lid 4 f. -/
  | plantenbakOfBank
  /-- Al het andere. Lid 4 g: vrij als het college dit voorwerp heeft aangewezen. -/
  | overig (voorwerp : String)

/-- De categorie van lid 4 waar het gebruik onder valt. -/
def Art2_10_Gebruik.categorie : Art2_10_Gebruik → Option Art2_10_Categorie
  | .activiteit .. | .verkoop _ | .meningsuiting => none
  | .terras .. => some .terras
  | .uitstalling => some .uitstalling
  | .bouwobject => some .bouwobject
  | .container => some .container
  | .reclamebord => some .reclamebord
  | .plantenbakOfBank => some .plantenbakOfBank
  | .overig _ => some .aangewezenVoorwerp

/-- Een besluit van het college dat voorwerpen aanwijst (lid 4 g). -/
@[artikel "2:10"]
structure Art2_10_Lid4g_Besluit where
  looptijd : Wetgeving.Looptijd
  voorwerpen : List String
  deriving DecidableEq, Repr

/-- De feiten die 2:10 gebruikt. -/
@[artikel "2:10"]
structure Art2_10_Situatie where
  gebruik : Art2_10_Gebruik
  plaats : H1.Plaats
  /-- De dag waarop het gebruik begint. -/
  dag : Dag
  /-- Lid 1: het gebruik is anders dan overeenkomstig de publieke functie (open norm). -/
  andersDanPubliekeFunctie : Bool := true
  vergunning : Bool := false
  /-- Lid 4 aanhef en lid 5: de nadere regels van het college. Een regel werkt alleen voor zijn eigen
  categorie. -/
  nadereRegels : List Art2_10_NadereRegel := []
  /-- Lid 4 g. -/
  aanwijzingen : List Art2_10_Lid4g_Besluit := []
  /-- Lid 4 c/d: de dag van de melding aan het college (`none`: geen melding). -/
  melding : Option Dag := none
  /-- Lid 6: de feiten over een weg of waterstaatswerk van Rijk, provincie of waterschap. -/
  beperkingengebied : Beperkingengebiedactiviteit := {}

/-- De kalenderdatum van het gebruik. -/
def Art2_10_Situatie.datum (s : Art2_10_Situatie) : Datum := Wetgeving.Kalender.datumVan s.dag

/-- APV 2:10 lid 3: uitgezonderd zonder verdere voorwaarden. -/
@[artikel "2:10" 3]
def art2_10_lid3_uitgezonderd (s : Art2_10_Situatie) : Bool :=
  match s.gebruik with
  | .activiteit a => art2_24_isEvenement s.datum a
  | .verkoop a => H5.art5_17_standplaats { a with dag := s.datum }
  | .meningsuiting => true
  | _ => false

/-- APV 2:10 lid 4 c/d: melding "uiterlijk vijf werkdagen van tevoren" (`Werkdagen.lean`). -/
@[artikel "2:10" 4]
def art2_10_lid4_meldingTijdig (s : Art2_10_Situatie) : Bool := meldingVooraf 5 s.dag s.melding

/-- APV 2:10 lid 4 aanhef: aan de geldende nadere regels voor deze categorie wordt voldaan.
**Interpretatie:** zijn er geen nadere regels, dan is aan deze voorwaarde voldaan. -/
@[artikel "2:10" 4]
def art2_10_lid4_regelsNageleefd (s : Art2_10_Situatie) : Bool :=
  s.nadereRegels.all fun n =>
    s.gebruik.categorie != some n.categorie || !n.looptijd.geldtOp s.datum || n.nageleefd

/-- APV 2:10 lid 4: uitgezonderd mits aan de nadere regels wordt voldaan, en voor
bouwobjecten en containers mits tijdig gemeld. -/
@[artikel "2:10" 4]
def art2_10_lid4_uitgezonderd (s : Art2_10_Situatie) : Bool :=
  art2_10_lid4_regelsNageleefd s &&
  match s.gebruik with
  | .terras b z v => art2_27_isTerras b z v
  | .uitstalling | .reclamebord | .plantenbakOfBank => true
  | .bouwobject | .container => art2_10_lid4_meldingTijdig s
  | .overig v => s.aanwijzingen.any fun b => b.looptijd.geldtOp s.datum && b.voorwerpen.contains v
  | _ => false

/-- **Een voorwerp dat niet in lid 4 staat, is pas vrij als het college het heeft aangewezen**, en niet als het college niets deed
(onderdeel g). -/
theorem art2_10_lid4g_pasNaAanwijzing (s : Art2_10_Situatie) (v : String) (hg : s.gebruik = .overig v) :
    art2_10_lid4_uitgezonderd { s with aanwijzingen := [] } = false ∧
    art2_10_lid4_uitgezonderd { s with nadereRegels := [], aanwijzingen := [⟨⟨s.datum, none⟩, [v]⟩] } = true := by
  constructor
  · simp [art2_10_lid4_uitgezonderd, hg]
  · simp [art2_10_lid4_uitgezonderd, art2_10_lid4_regelsNageleefd, hg, Wetgeving.Looptijd.geldtOp, Art2_10_Situatie.datum]

/-- APV 2:10 lid 1 met de uitzonderingen van lid 3, 4 en 6: overtreding. -/
@[artikel "2:10" 1]
def art2_10_verboden (s : Art2_10_Situatie) : Prop :=
  overtreding (H1.art1_1_openbarePlaats s.plaats ∧ s.andersDanPubliekeFunctie)
    (s.vergunning ∨ art2_10_lid3_uitgezonderd s ∨ art2_10_lid4_uitgezonderd s ∨
      s.beperkingengebied.regelsGesteld)

instance : DecidablePred art2_10_verboden := fun s => by
  unfold art2_10_verboden; infer_instance

/-- APV 2:10 lid 7: het bevoegde bestuursorgaan. De burgemeester voor publiek openstaande
gebouwen en daarbij behorende erven (art. 174 lid 1 Gemeentewet), anders het college. -/
@[artikel "2:10" 7]
def art2_10_lid7_bevoegd (o : Wetgeving.Gemeentewet.Art174_Object) : Bestuursorgaan :=
  if Wetgeving.Gemeentewet.art174_lid1_publiekGebouwOfErf o then .burgemeester else .college

/-- APV 2:10 lid 7 volgt art. 174 lid 3 Gemeentewet: waar dat artikel de burgemeester met de
uitvoering belast, wijst ook de APV de burgemeester aan. -/
theorem art2_10_lid7_volgt_art174 (o : Wetgeving.Gemeentewet.Art174_Object)
    (h : Wetgeving.Gemeentewet.art174_lid1_publiekGebouwOfErf o = true) :
    (Wetgeving.Gemeentewet.art174_lid3_uitvoerder o).map Bestuursorgaan.vanGemeentewet =
      some (art2_10_lid7_bevoegd o) := by
  simp [Wetgeving.Gemeentewet.art174_lid3_publiekGebouwOfErf o h, art2_10_lid7_bevoegd, h,
    Bestuursorgaan.vanGemeentewet]

/-- APV 2:10 lid 7 volgt de hele verdeling van de Gemeentewet (art. 160 lid 1 onder b en
art. 174 lid 3) buiten openbare samenkomsten en vermakelijkheden. -/
theorem art2_10_lid7_volgt_art160 (o : Wetgeving.Gemeentewet.Art174_Object)
    (hs : o.openbareSamenkomst = false) (hv : o.openbareVermakelijkheid = false) :
    art2_10_lid7_bevoegd o =
      Bestuursorgaan.vanGemeentewet (Wetgeving.Gemeentewet.art160_verordeningUitvoerder o) := by
  unfold art2_10_lid7_bevoegd Wetgeving.Gemeentewet.art160_verordeningUitvoerder
    Wetgeving.Gemeentewet.art174_lid3_uitvoerder Wetgeving.Gemeentewet.art174_lid1_onderToezicht
  cases h : Wetgeving.Gemeentewet.art174_lid1_publiekGebouwOfErf o <;>
    simp [hs, hv, Wetgeving.Gemeentewet.art160_lid1_b_uitvoerder, Bestuursorgaan.vanGemeentewet]

/-- APV 2:10 lid 2: weigeringsgronden (facultatief: "kan worden geweigerd"). -/
@[artikel "2:10" 2]
inductive Art2_10_Weigeringsgrond where
  /-- a: schade, gevaar voor bruikbaarheid of veilig gebruik, belemmering van beheer. -/
  | schadeOfGevaar
  /-- b: strijd met redelijke eisen van welstand. -/
  | welstand
  /-- c: overlast voor gebruikers van nabijgelegen onroerende zaken. -/
  | overlast
  deriving DecidableEq, Repr

/-- APV 2:10 lid 2: aanwezigheid van een facultatieve weigeringsgrond. -/
@[artikel "2:10" 2]
def art2_10_lid2_kanWeigeren (aanwezig : List Art2_10_Weigeringsgrond) : Bool := aanwezig != []

/-- APV 2:10 lid 5: "Het college stelt nadere regels voor de categorieën, bedoeld in het vierde lid":
voor elke categorie geldt op deze dag een regeling. -/
@[artikel "2:10" 5]
def art2_10_lid5_nageleefd (regels : List Art2_10_NadereRegel) (op : Datum) : Bool :=
  [Art2_10_Categorie.terras, .uitstalling, .bouwobject, .container, .reclamebord, .plantenbakOfBank,
    .aangewezenVoorwerp].all fun c => regels.any fun n => n.categorie == c && n.looptijd.geldtOp op

/-- Zonder nadere regels heeft het college lid 5 niet uitgevoerd. Er zijn er geen gevonden. -/
theorem art2_10_lid5_zonderRegels (op : Datum) : art2_10_lid5_nageleefd [] op = false := rfl

open Wetgeving.WetAlgemeneBepalingenOmgevingsrecht (LokaleActiviteit) in
/-- APV 2:10 lid 8: paragraaf 4.1.3.3 Awb geldt niet, tenzij de vergunning een omgevingsvergunning is;
dan zegt lid 8 niets. Het Omgevingsbesluit bepaalt welke lokale vergunning dat is. -/
@[artikel "2:10" 8]
def art2_10_lid8_regeling (a : LokaleActiviteit) : Wetgeving.Dienstenwet.Regeling :=
  if Wetgeving.Omgevingsbesluit.art2_1a_isOmgevingsvergunning a then .zwijgt else .nietVanToepassing

/-- Voorwerpen plaatsen staat niet op de lijst van het Omgevingsbesluit. De vergunning van 2:10 is dus
geen omgevingsvergunning en ontstaat nooit van rechtswege. -/
theorem art2_10_lid8_voorwerpen (p : Bool) :
    art2_10_lid8_regeling (lokaleActiviteit ⟨2, 10, .geen⟩ p) = .nietVanToepassing := by cases p <;> rfl

/-- Een container op vrijdag 9 februari 2024, voor de voorbeelden. -/
@[artikel "2:10"]
def art2_10_voorbeeldContainer : Art2_10_Situatie :=
  { gebruik := .container, plaats := voorbeeldStraat, dag := voorbeelddag.nr
    melding := some (⟨2024, 2, 2⟩ : Datum).nr }

/-- Gemeld op vrijdag 2 februari is precies vijf werkdagen van tevoren. Een melding op zaterdag
3 februari is te laat; zonder vergunning is dat een overtreding. In een voor publiek open gebouw geldt
2:10 niet. -/
theorem art2_10_vijfWerkdagenVooraf :
    ¬ art2_10_verboden art2_10_voorbeeldContainer ∧
    art2_10_verboden { art2_10_voorbeeldContainer with
      melding := some (⟨2024, 2, 3⟩ : Datum).nr } ∧
    ¬ art2_10_verboden { art2_10_voorbeeldContainer with
      melding := none, plaats := { openVoorPubliek := true, grondwet := { gebouw := true } } } := by
  decide +kernel

/-- Lid 6: bij werk in de berm van een provinciale weg geldt de omgevingsverordening en niet 2:10. -/
example : ¬ art2_10_verboden { art2_10_voorbeeldContainer with
    melding := none, beperkingengebied := .voorbeeldProvincialeBerm } := by decide +kernel

/-- Lid 3: een viskraam is een standplaats en dus uitgezonderd; dezelfde kraam zonder vaste plaats
niet. Een straatfeest is een evenement; een betoging niet, zodat daar 2:10 geldt. Alleen de
voorwerpen waarop een mening staat zijn bij een betoging uitgezonderd. -/
example :
    let bij (g : Art2_10_Gebruik) : Art2_10_Situatie :=
      { gebruik := g, plaats := voorbeeldStraat, dag := voorbeelddag.nr }
    ¬ art2_10_verboden (bij (.verkoop H5.art5_17_voorbeeldViskraam)) ∧
    art2_10_verboden (bij (.verkoop { H5.art5_17_voorbeeldViskraam with vastePlaats := false })) ∧
    ¬ art2_10_verboden (bij (.activiteit { mede := some .straatfeestOfBuurtbarbecue })) ∧
    art2_10_verboden (bij (.activiteit { manifestatie := some .betoging })) ∧
    ¬ art2_10_verboden (bij .meningsuiting) := by
  decide +kernel

/-- Lid 3 werkt zonder voorwaarden: een evenement is uitgezonderd, ook als er niet aan
nadere regels wordt voldaan. Voor een terras (lid 4) is dat anders. -/
theorem art2_10_lid3_onvoorwaardelijk_lid4_niet :
    let regel : Art2_10_NadereRegel := ⟨⟨⟨2024, 1, 1⟩, none⟩, .terras, false⟩
    let bij (g : Art2_10_Gebruik) (n : List Art2_10_NadereRegel) : Art2_10_Situatie :=
      { gebruik := g, plaats := voorbeeldStraat, dag := voorbeelddag.nr, nadereRegels := n }
    ¬ art2_10_verboden (bij (.activiteit {}) [regel]) ∧
    art2_10_verboden (bij (.terras true true true) [regel]) ∧
    ¬ art2_10_verboden (bij (.terras true true true) []) := by
  decide +kernel

/-- Een geschonden regel voor terrassen raakt een tijdig gemelde container niet; een geschonden regel
voor containers wel. -/
example :
    let regel (c : Art2_10_Categorie) : Art2_10_NadereRegel := ⟨⟨⟨2024, 1, 1⟩, none⟩, c, false⟩
    ¬ art2_10_verboden { art2_10_voorbeeldContainer with nadereRegels := [regel .terras] } ∧
    art2_10_verboden { art2_10_voorbeeldContainer with nadereRegels := [regel .container] } := by
  decide +kernel

/-- Lid 4 g: een ander voorwerp is alleen vrij zolang een aanwijzing geldt. Het laadsnoerbesluit van
2016 gold op 9 februari 2024 niet meer. -/
theorem art2_10_lid4_g_laadsnoer :
    let snoer (d : Datum) : Art2_10_Situatie :=
      { gebruik := .overig "laadsnoer", plaats := voorbeeldStraat, dag := d.nr
        aanwijzingen := [⟨Wetgeving.NadereRegelsOpenbarePlaats.art3_looptijd, ["laadsnoer"]⟩] }
    ¬ art2_10_verboden (snoer ⟨2017, 6, 1⟩) ∧ art2_10_verboden (snoer voorbeelddag) := by
  decide +kernel

/-- Gebruik overeenkomstig de publieke functie is nooit een overtreding van 2:10. -/
theorem art2_10_publieke_functie_vrij (s : Art2_10_Situatie)
    (h : s.andersDanPubliekeFunctie = false) : ¬ art2_10_verboden s := by
  simp [art2_10_verboden, overtreding, h]

/-! ## APV 2:11 (Omgevings-)vergunning voor het aanleggen, beschadigen en veranderen van
een weg -/

/-- De werkzaamheden van 2:11 lid 1. -/
@[artikel "2:11"]
inductive Art2_11_Werk where
  | wegAanleggen | verhardingOpbreken | gravenOfSpitten | aardOfBreedteVeranderen | andereVerandering
  deriving DecidableEq, Repr

/-- De feiten van 2:11. Elke regeling uit lid 3 krijgt haar eigen feiten en beslist zelf. -/
@[artikel "2:11"]
structure Art2_11_Situatie where
  werk : Art2_11_Werk
  /-- De plaats van het werk. Bij de aanleg van een weg hoeft daar nog geen weg te zijn. -/
  plaats : H1.Plaats
  /-- Er is een vergunning en het werk wijkt er niet van af. -/
  vergunningGevolgd : Bool := false
  /-- Lid 2: in opdracht van een bestuursorgaan of openbaar lichaam (een feit). -/
  inOpdrachtOverheid : Bool := false
  /-- Lid 3: een weg of waterstaatswerk van Rijk, provincie of waterschap. -/
  beperkingengebied : Beperkingengebiedactiviteit := {}
  /-- Lid 3: het verkeersgedrag, voor art. 5 van de Wegenverkeerswet 1994. -/
  wvw : Option Wetgeving.Wegenverkeerswet1994.Art5_Gedraging := none
  wegenwet : Option Wetgeving.Wegenwet.Wegwerk := none
  sr : Wetgeving.WetboekVanStrafrecht.Situatie := {}
  telecom : Option Wetgeving.Telecommunicatiewet.Kabelwerk := none
  deriving DecidableEq, Repr

/-- APV 2:11 lid 1: werk aan een weg in de zin van APV 1:1, of de aanleg van een weg. -/
@[artikel "2:11" 1]
def art2_11_lid1_wegwerk (s : Art2_11_Situatie) : Prop :=
  s.werk = .wegAanleggen ∨ H1.art1_1_weg s.plaats

/-- APV 2:11 lid 3: een andere regeling stelt regels of voorziet in de situatie. -/
@[artikel "2:11" 3]
def art2_11_lid3_uitgezonderd (s : Art2_11_Situatie) : Bool :=
  s.beperkingengebied.regelsGesteld || s.wvw.any Wetgeving.Wegenverkeerswet1994.art5_verboden ||
    s.wegenwet.any Wetgeving.Wegenwet.art14_art17_voorziet || s.sr.voorziet ||
    s.telecom.any Wetgeving.Telecommunicatiewet.art5_4_voorziet

/-- APV 2:11: wegwerkzaamheden zonder (of in afwijking van) vergunning. -/
@[artikel "2:11"]
def art2_11_verboden (s : Art2_11_Situatie) : Prop :=
  overtreding (art2_11_lid1_wegwerk s)
    (s.vergunningGevolgd ∨ s.inOpdrachtOverheid ∨ art2_11_lid3_uitgezonderd s)

instance : DecidablePred art2_11_verboden := fun s => by
  unfold art2_11_verboden art2_11_lid1_wegwerk; infer_instance

/-- Een particulier die een gewone straat opbreekt, heeft een vergunning nodig. Een aanbieder die
glasvezel voor een openbaar netwerk legt niet: de Telecommunicatiewet voorziet daarin. Voor een
bedrijfsnetwerk wel. -/
example :
    let s : Art2_11_Situatie := { werk := .verhardingOpbreken, plaats := voorbeeldStraat }
    let glas := Wetgeving.Telecommunicatiewet.voorbeeldGlasvezel
    art2_11_verboden s ∧
    ¬ art2_11_verboden { s with telecom := some glas } ∧
    art2_11_verboden { s with telecom := some { glas with netwerk := {} } } ∧
    ¬ art2_11_verboden { s with inOpdrachtOverheid := true } := by
  decide +kernel

/-- APV 2:11 lid 3 "bij of krachtens de Telecommunicatiewet": kabelwerk waarvoor de
Telecommunicatieverordening Nissewaard een meldtermijn geeft, valt nooit onder het verbod. -/
theorem art2_11_lid3_telecommunicatieverordening (s : Art2_11_Situatie)
    (w : Wetgeving.TelecommunicatieverordeningNissewaard.Werkzaamheid)
    (hs : s.telecom = some w.werk)
    (h : (Wetgeving.TelecommunicatieverordeningNissewaard.art3_meldtermijn w).isSome = true) :
    ¬ art2_11_verboden s := by
  rw [Wetgeving.TelecommunicatieverordeningNissewaard.art3_meldtermijn_iff] at h
  simp [art2_11_verboden, overtreding, art2_11_lid3_uitgezonderd, hs, h]

/-- De andere regelingen: onderhoud door de gemeente volgt de Wegenwet, een onverlichte opgraving valt
onder art. 427 onder 2° Sr en gevaar op de weg onder art. 5 Wvw 1994. Is de opgraving verlicht en is er
geen gevaar, dan geldt 2:11. Wie het gevaarlijkst werkt, overtreedt dus niet 2:11 maar de andere wet. -/
example :
    let s : Art2_11_Situatie := { werk := .gravenOfSpitten, plaats := voorbeeldStraat }
    let onderhoud : Wetgeving.Wegenwet.Wegwerk :=
      { weg := { opLegger := true }, werk := .onderhoudOfVerbetering, door := some .gemeente }
    ¬ art2_11_verboden { s with wegenwet := some onderhoud } ∧
    ¬ art2_11_verboden { s with sr := { voorwerpOfOpgraving := some ⟨true, false⟩ } } ∧
    art2_11_verboden { s with sr := { voorwerpOfOpgraving := some ⟨true, true⟩ } } ∧
    ¬ art2_11_verboden { s with wvw := some { plaats := s.plaats.wegvak, gevaar := .mogelijk } } ∧
    art2_11_verboden { s with wvw := some { plaats := s.plaats.wegvak } } := by
  decide +kernel

/-! ## APV 2:12 Maken, veranderen van een uitweg -/

/-- APV 2:12 lid 2: de verplichte weigeringsgronden ("In afwijking van het bepaalde in
artikel 1:8 wordt de vergunning geweigerd"). -/
@[artikel "2:12" 2]
structure Art2_12_Feiten where
  /-- a: gevaar voor het verkeer op de weg. -/
  verkeersgevaar : Bool
  /-- b: zonder noodzaak ten koste van een openbare parkeerplaats. -/
  parkeerplaatsZonderNoodzaak : Bool
  /-- c: onaanvaardbare aantasting van openbaar groen. -/
  groenAangetast : Bool
  /-- d: het perceel heeft al een uitweg, … -/
  alOntsloten : Bool
  /-- … en de tweede uitweg gaat ten koste van parkeerplaats of openbaar groen. -/
  tenKosteVanParkerenOfGroen : Bool
  deriving DecidableEq, Repr

/-- APV 2:12 lid 2: de vergunning **moet** geweigerd worden. -/
@[artikel "2:12" 2]
def art2_12_lid2_moetWeigeren (f : Art2_12_Feiten) : Bool :=
  f.verkeersgevaar || f.parkeerplaatsZonderNoodzaak || f.groenAangetast ||
  (f.alOntsloten && f.tenKosteVanParkerenOfGroen)

/-- Onderdeel d is niet overbodig: een tweede uitweg die (met noodzaak) een parkeerplaats
kost, valt niet onder b maar wel onder d. -/
theorem art2_12_lid2_d_niet_overbodig :
    ∃ f : Art2_12_Feiten, art2_12_lid2_moetWeigeren f = true ∧
      f.verkeersgevaar = false ∧ f.parkeerplaatsZonderNoodzaak = false ∧
      f.groenAangetast = false :=
  ⟨⟨false, false, false, true, true⟩, rfl, rfl, rfl, rfl⟩

/-- APV 2:12 lid 1 en 3: een uitweg maken of een bestaande uitweg veranderen zonder vergunning. De
uitweg komt uit op `naar`; dat moet een weg zijn in de zin van APV 1:1. -/
@[artikel "2:12"]
def art2_12_verboden (maaktOfVerandertUitweg : Bool) (naar : H1.Plaats) (vergunningGevolgd : Bool)
    (beperkingengebied : Beperkingengebiedactiviteit) : Prop :=
  overtreding (maaktOfVerandertUitweg ∧ H1.art1_1_weg naar)
    (vergunningGevolgd ∨ beperkingengebied.regelsGesteld)

/-- Een uitweg naar een gemeentelijke straat vraagt een APV-vergunning, een uitweg naar een provinciale
weg niet: daar geldt de omgevingsverordening. Een uitweg naar een plantsoen valt niet onder 2:12. -/
example : art2_12_verboden true voorbeeldStraat false {} ∧
    ¬ art2_12_verboden true voorbeeldStraat false .voorbeeldProvincialeBerm ∧
    ¬ art2_12_verboden true H1.voorbeeldPlantsoen false {} := by
  simp only [art2_12_verboden, overtreding]; decide

/-! ## APV 2:14 Winkelwagentjes -/

/-- APV 2:14 lid 1 (met lid 3): de plichten van een winkelier die winkelwagentjes ter
beschikking stelt. Onder b vervalt als de Omgevingswet erin voorziet: art. 22.53 van het omgevingsplan
regelt het opruimen binnen 25 meter van de winkel. `afstandM`: de afstand van het wagentje. -/
@[artikel "2:14" 1]
def art2_14_lid1_nageleefd (herkenningsteken terstondVerwijderd : Bool)
    (winkel : Wetgeving.InvoeringsbesluitOmgevingswet.Activiteitfeiten) (afstandM : Nat) : Bool :=
  herkenningsteken &&
    (terstondVerwijderd || Samenloop.apv2_14_voorziet winkel afstandM)

/-- Een wagentje op 20 meter van de winkel valt onder het omgevingsplan, op 60 meter onder de APV. -/
example :
    let winkel : Wetgeving.InvoeringsbesluitOmgevingswet.Activiteitfeiten :=
      { plaats := .bouwwerk, milieubelastend := true }
    art2_14_lid1_nageleefd true false winkel 20 = true ∧
    art2_14_lid1_nageleefd true false winkel 60 = false := by decide

/-- APV 2:14 lid 2: winkelwagentje na gebruik onbeheerd achterlaten op een openbare plaats. -/
@[artikel "2:14" 2]
def art2_14_lid2_verboden (p : H1.Plaats) (onbeheerdAchtergelaten : Bool) : Prop :=
  H1.art1_1_openbarePlaats p ∧ onbeheerdAchtergelaten

/-- Lid 3 ontheft niet van onderdeel a: zonder herkenningsteken is lid 1 altijd geschonden. -/
theorem art2_14_lid3_alleen_b (b : Bool) (w) (a : Nat) :
    art2_14_lid1_nageleefd false b w a = false := by
  simp [art2_14_lid1_nageleefd]

/-! ## APV 2:15, 2:16, 2:17 -/

/-- APV 2:15: beplanting of voorwerp dat het uitzicht van het wegverkeer belemmert of
anderszins hinder of gevaar oplevert. Of dat zo is, is een open norm. -/
@[artikel "2:15"]
def art2_15_verboden (uitzichtBelemmerd hinderOfGevaar : Prop) : Prop :=
  uitzichtBelemmerd ∨ hinderOfGevaar

/-- De afsluitingen van 2:16. -/
@[artikel "2:16"]
inductive Art2_16_Afsluiting where
  | straatkolk | rioolput | brandkraan | andereNutsafsluiting
  deriving DecidableEq, Repr

/-- De handelingen van 2:16. -/
@[artikel "2:16"]
inductive Art2_16_Handeling where
  | openen | onzichtbaarMaken | afdekken
  deriving DecidableEq, Repr

/-- APV 2:16: een onbevoegde opent, verbergt of dekt een afsluiting af. -/
@[artikel "2:16"]
def art2_16_verboden (_a : Art2_16_Afsluiting) (_h : Art2_16_Handeling) (bevoegd : Bool) :
    Prop :=
  bevoegd = false

/-- APV 2:17 lid 2: art. 427, aanhef en onder 1° of 3°, Sr voorziet in de situatie. -/
@[artikel "2:17" 2]
def art2_17_lid2_srVoorziet (o1 : Wetgeving.WetboekVanStrafrecht.Art427_Onder1)
    (o3 : Wetgeving.WetboekVanStrafrecht.Art427_Onder3) : Bool :=
  Wetgeving.WetboekVanStrafrecht.art427_onder1_vervuld o1 ||
    Wetgeving.WetboekVanStrafrecht.art427_onder3_vervuld o3

/-- APV 2:17: een betreedbaar deel van een bouwwerk dat lager ligt dan de aangrenzende weg levert gevaar
op voor weggebruikers, en art. 427 onder 1° of 3° Sr voorziet er niet in (lid 2). -/
@[artikel "2:17"]
def art2_17_overtreding (b : H1.Bouwsel) (aangrenzend : H1.Plaats)
    (betreedbaarDeelLagerDanWeg gevaar : Bool)
    (o1 : Wetgeving.WetboekVanStrafrecht.Art427_Onder1)
    (o3 : Wetgeving.WetboekVanStrafrecht.Art427_Onder3) : Prop :=
  overtreding (H1.art1_1_bouwwerk b ∧ H1.art1_1_weg aangrenzend ∧ betreedbaarDeelLagerDanWeg ∧ gevaar)
    (art2_17_lid2_srVoorziet o1 o3)

/-- Een gevaarlijke keldertrap onder een schuur aan de straat valt onder 2:17, aan een plantsoen niet. -/
example : art2_17_overtreding H1.voorbeeldSchuur voorbeeldStraat true true ⟨false, false, false⟩
      ⟨false, false⟩ ∧
    ¬ art2_17_overtreding H1.voorbeeldSchuur H1.voorbeeldPlantsoen true true ⟨false, false, false⟩
      ⟨false, false⟩ := by
  simp only [art2_17_overtreding, overtreding]; decide

/-- Heeft de eigenaar of gebruiker van een kelderingang aan de openbare weg niet de nodige
voorzorg genomen, dan is art. 427 onder 1° Sr vervuld en geldt APV 2:17 lid 1 niet: de
strafbepaling uit het wetboek gaat voor (geldboete eerste categorie in plaats van APV 6:1). -/
theorem art2_17_wijkt_voor_427 (b : H1.Bouwsel) (p : H1.Plaats) (l g : Bool)
    (o3 : Wetgeving.WetboekVanStrafrecht.Art427_Onder3) :
    ¬ art2_17_overtreding b p l g ⟨true, true, false⟩ o3 := by
  simp [art2_17_overtreding, art2_17_lid2_srVoorziet, overtreding,
    Wetgeving.WetboekVanStrafrecht.art427_onder1_vervuld]

/-! ## APV 2:19 Gevaarlijk of hinderlijk voorwerp

Maten in centimeters: "lager dan 2,2 meter" is `< 220`, "op grotere afstand dan 0,25 meter"
is `> 25`. Beide grenzen zijn strikt.
-/

/-- Feiten bij 2:19. -/
@[artikel "2:19"]
structure Art2_19_Situatie where
  /-- De plaats waar het voorwerp hangt; dat moet een weg zijn (APV 1:1). -/
  plaats : H1.Plaats
  /-- Prikkeldraad, schrikdraad, puntdraad of ander scherp voorwerp. -/
  scherp : Bool := true
  /-- Op, aan of boven het deel daarvan dat voor voetgangers of (brom)fietsers is bestemd. -/
  bijVoetOfFietsdeel : Bool := true
  /-- Hoogte boven dat weggedeelte, in cm. -/
  hoogte : Cm
  /-- Lid 2: aangebracht op van de weg af gerichte delen van een afscheiding. -/
  afgewendDeel : Bool := false
  /-- Lid 2: afstand tot de uiterste boord van de weg, in cm. -/
  afstandBoord : Cm := 0
  /-- Lid 3: het gevaar op de weg, en de hinder voor het verkeer, voor art. 5 WVW 1994. -/
  gevaar : Wetgeving.Wegenverkeerswet1994.Art5_Mate := .geen
  hinderVoorHetVerkeer : Wetgeving.Wegenverkeerswet1994.Art5_Mate := .geen
  deriving DecidableEq, Repr

/-- APV 2:19 lid 1. -/
@[artikel "2:19" 1]
def art2_19_lid1_verbod (s : Art2_19_Situatie) : Prop :=
  s.scherp ∧ H1.art1_1_weg s.plaats ∧ s.bijVoetOfFietsdeel ∧ s.hoogte < 220

/-- APV 2:19 lid 2. -/
@[artikel "2:19" 2]
def art2_19_lid2_uitzondering (s : Art2_19_Situatie) : Prop :=
  s.afgewendDeel ∧ 25 < s.afstandBoord

/-- APV 2:19 lid 3: art. 5 WVW 1994 "voorziet in het geregelde onderwerp" als het de gedraging
verbiedt. Interpretatiekeuze: dat is het geval zodra het voorwerp gevaar op de weg veroorzaakt of kan
veroorzaken. -/
@[artikel "2:19" 3]
def art2_19_lid3_uitzondering (s : Art2_19_Situatie) : Bool :=
  Wetgeving.Wegenverkeerswet1994.art5_verboden
    { plaats := s.plaats.wegvak, gevaar := s.gevaar, hinderVoorHetVerkeer := s.hinderVoorHetVerkeer }

/-- APV 2:19 lid 1–3: overtreding. -/
@[artikel "2:19"]
def art2_19_verboden (s : Art2_19_Situatie) : Prop :=
  overtreding (art2_19_lid1_verbod s) (art2_19_lid2_uitzondering s ∨ art2_19_lid3_uitzondering s)

instance : DecidablePred art2_19_verboden := fun s => by
  unfold art2_19_verboden art2_19_lid1_verbod art2_19_lid2_uitzondering; infer_instance

/-- APV 2:19 met art. 5 Wvw 1994: scherpe voorwerpen lager dan 2,2 m boven het voet- of
fietsgedeelte van een openbare weg kunnen bijna altijd gevaar op de weg veroorzaken. Dan
verbiedt art. 5 het al en geldt 2:19 niet. De APV en de Wvw gebruiken hetzelfde begrip "weg"; buiten de
weg geldt 2:19 dus ook niet. De APV-norm houdt alleen betekenis waar geen gevaar of hinder kan
ontstaan. -/
theorem art2_19_lid3_art5_gaatVoor (s : Art2_19_Situatie)
    (h : s.gevaar.minstensMogelijk = true ∨ s.hinderVoorHetVerkeer.minstensMogelijk = true) :
    ¬ art2_19_verboden s := by
  rintro ⟨⟨_, hw, _⟩, hn⟩
  refine hn (.inr ?_)
  unfold H1.art1_1_weg at hw
  rcases h with h | h <;>
    simp [art2_19_lid3_uitzondering, Wetgeving.Wegenverkeerswet1994.art5_verboden, hw, h]

/-- Op een pad dat geen weg is, geldt 2:19 niet. -/
example : ¬ art2_19_verboden { plaats := H1.voorbeeldPlantsoen, hoogte := 100 } := by decide

/-- De grenzen: op precies 2,20 m mag het; op precies 0,25 m van de boord niet. -/
example : ¬ art2_19_verboden { plaats := voorbeeldStraat, hoogte := 220 } := by decide
example : art2_19_verboden { plaats := voorbeeldStraat, hoogte := 219 } := by decide
example : art2_19_verboden
    { plaats := voorbeeldStraat, hoogte := 100, afgewendDeel := true, afstandBoord := 25 } := by decide
example : ¬ art2_19_verboden
    { plaats := voorbeeldStraat, hoogte := 100, afgewendDeel := true, afstandBoord := 26 } := by decide

/-- Vanaf 2,2 meter hoogte is er nooit een overtreding, wat de rest ook is. -/
theorem art2_19_hoog_genoeg (s : Art2_19_Situatie) (h : 220 ≤ s.hoogte) :
    ¬ art2_19_verboden s := by
  intro ⟨⟨_, _, _, hl⟩, _⟩; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hl h)

/-! ## APV 2:21 Voorzieningen voor verkeer en verlichting -/

/-- APV 2:21: de rechthebbende op een bouwwerk moet aanbrengen e.d. van verkeers- en
verlichtingsvoorzieningen gedogen, tenzij hoofdstuk 10 Omgevingswet erin voorziet (lid 2). `recht`: het
recht van de betrokkene op de zaak `object`; het Burgerlijk Wetboek beslist of dat zeggenschap geeft. -/
@[artikel "2:21"]
def art2_21_gedoogplicht (bouwsel : H1.Bouwsel) (recht : Option Wetgeving.BurgerlijkWetboek.Recht)
    (object : Wetgeving.BurgerlijkWetboek.Object) (voorzieningVerkeerOfVerlichting : Bool)
    (ow : Wetgeving.Omgevingswet.Art10_2_Feiten)
    (beschikking : Option Wetgeving.Omgevingswet.Gedoogplichtbeschikking := none) : Bool :=
  decide (H1.art1_1_bouwwerk bouwsel) && rechthebbendeOp recht object &&
    voorzieningVerkeerOfVerlichting && !Wetgeving.Omgevingswet.art10_voorziet ow beschikking

/-- Een lantaarn aan de gevel moet de eigenaar op grond van 2:21 dulden. Een verkeersbord van de
wegbeheerder valt onder art. 10.2 Omgevingswet. Een hypotheekhouder heeft geen zeggenschap en is niet
verplicht. -/
example :
    let w := Wetgeving.BurgerlijkWetboek.voorbeeldWoning
    let lantaarn : Wetgeving.Omgevingswet.Art10_2_Feiten :=
      { doorOfNamensBeheerder := true, voorwerp := .verlichtingsarmatuur }
    art2_21_gedoogplicht H1.voorbeeldSchuur (some .eigendom) w true lantaarn = true ∧
    art2_21_gedoogplicht H1.voorbeeldSchuur (some .eigendom) w true
      { lantaarn with voorwerp := .meetmiddelOfTeken } = false ∧
    art2_21_gedoogplicht H1.voorbeeldSchuur (some .hypotheek) w true lantaarn = false := by
  decide

/-! ## APV 2:23 Veiligheid op het ijs -/

/-- De gedragingen van 2:23 lid 1. -/
@[artikel "2:23"]
inductive Art2_23_Gedraging where
  /-- a: ijsvlakte beschadigen, verontreinigen, versperren of verkeer belemmeren. -/
  | ijsvlakte
  /-- b: veiligheidsbakens verplaatsen, wegnemen, beschadigen of gebruik verijdelen. -/
  | baken
  deriving DecidableEq, Repr

/-- Hetzelfde gedrag in de Verordening nautisch beheer Zuid-Holland 2022. -/
def Art2_23_Gedraging.nautisch :
    Art2_23_Gedraging → Wetgeving.VerordeningNautischBeheerZuidHolland2022.Gedrag
  | .ijsvlakte => .ijsvlakte
  | .baken => .baken

/-- De feiten van 2:23. -/
@[artikel "2:23"]
structure Art2_23_Situatie where
  gedraging : Art2_23_Gedraging
  /-- De ijsvlakte is voor het publiek toegankelijk. -/
  publiekToegankelijkIjs : Bool := true
  datum : Datum := voorbeelddag
  sr : Wetgeving.WetboekVanStrafrecht.Situatie := {}
  /-- De plaats volgens de Zuid-Hollandse Omgevingsverordening, als het ijs op een vaarweg ligt. -/
  vaarweg : Option Wetgeving.ZuidHollandseOmgevingsverordening.Art3_157_Feiten := none
  /-- De vaarweg volgens de Verordening nautisch beheer. -/
  nautischeVaarweg : Option Wetgeving.ZuidHollandseOmgevingsverordening.Vaarwegnummer := none
  /-- De oude omgevingsverordening, die tot 2024 gold, voorzag erin. Haar inhoud is niet geformaliseerd;
  daarom moet dit altijd worden opgegeven. Vanaf 1 januari 2024 maakt het geen verschil
  (`art2_23_lid2_alleenSr`). -/
  oudeVerordeningVoorziet : Bool
  deriving DecidableEq, Repr

open Wetgeving.ZuidHollandseOmgevingsverordening (Titellezing) in
/-- APV 2:23 lid 2: het Wetboek van Strafrecht of een van de twee provinciale verordeningen voorziet
erin. `lezing`: de APV noemt de "Omgevingsverordening Zuid-Holland", die op 1 januari 2024 is
ingetrokken; de lezing bepaalt of haar opvolger meetelt. -/
@[artikel "2:23" 2]
def art2_23_lid2_uitgezonderd (lezing : Titellezing) (s : Art2_23_Situatie) : Bool :=
  s.sr.voorziet ||
    (match s.vaarweg with
      | some f => Wetgeving.ZuidHollandseOmgevingsverordening.art15_1_voorzietIjs lezing s.datum
          s.oudeVerordeningVoorziet f
      | none => Wetgeving.ZuidHollandseOmgevingsverordening.art15_1_oudeVerordeningGeldt s.datum &&
          s.oudeVerordeningVoorziet) ||
    Wetgeving.VerordeningNautischBeheerZuidHolland2022.art6_art7_voorziet s.nautischeVaarweg
      s.gedraging.nautisch

open Wetgeving.ZuidHollandseOmgevingsverordening (Titellezing) in
/-- APV 2:23: verboden gedrag op een voor het publiek toegankelijke ijsvlakte, tenzij hogere
regelgeving erin voorziet (lid 2). -/
@[artikel "2:23"]
def art2_23_verboden (lezing : Titellezing) (s : Art2_23_Situatie) : Prop :=
  overtreding s.publiekToegankelijkIjs (art2_23_lid2_uitgezonderd lezing s)

/-- Op de peildatum voorziet in de letterlijke lezing alleen het Wetboek van Strafrecht in gedrag op
het ijs: de ene provinciale verordening is ingetrokken, de andere zegt niets over ijs. -/
theorem art2_23_lid2_alleenSr (s : Art2_23_Situatie) (h : s.datum = peildatum) :
    art2_23_lid2_uitgezonderd .letterlijk s = s.sr.voorziet := by
  have h0 : Wetgeving.ZuidHollandseOmgevingsverordening.art15_1_oudeVerordeningGeldt peildatum =
      false := by decide
  have hn : Wetgeving.VerordeningNautischBeheerZuidHolland2022.art6_art7_voorziet s.nautischeVaarweg
      s.gedraging.nautisch = false := by cases s.gedraging <;> rfl
  unfold art2_23_lid2_uitgezonderd
  rw [hn, h, h0]
  cases s.vaarweg <;>
    simp [Wetgeving.ZuidHollandseOmgevingsverordening.art15_1_voorzietIjs, h0]

/-- Wie zonder verlof een ijsvlakte op een openbare waterweg verspert, valt onder art. 427
onder 6° Sr; APV 2:23 lid 1 onder a wijkt dan (lid 2). -/
theorem art2_23_wijkt_voor_427_onder6 (l) (s : Art2_23_Situatie)
    (h : s.sr = { versperring := some ⟨true, true, false⟩ }) : ¬ art2_23_verboden l s := by
  have : s.sr.voorziet = true := by rw [h]; decide
  simp [art2_23_verboden, art2_23_lid2_uitgezonderd, overtreding, this]

/-- Op een dichtgevroren plas buiten elke vaarweg geldt 2:23, ook voor wie een baken weghaalt zonder
het te beschadigen. -/
example (oud : Bool) : art2_23_verboden .letterlijk
    { gedraging := .baken, oudeVerordeningVoorziet := oud } := by
  simp only [art2_23_verboden, overtreding]; cases oud <;> decide

end Wetgeving.APVNissewaard2020.H2
