import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.Mededeling
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Indiening
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Termijnen

/-!
# Awb, hoofdstuk 6: eisen aan bezwaar en beroep, ontvangst, doorzending en afdoening

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 6:1, 6:3, 6:5, 6:6, 6:13–6:17 en 6:21–6:24.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-! ## Afdeling 6.1: inleidende bepalingen -/

/-- Art. 6:1: hoofdstuk 6 en 7 gelden voor besluiten, en overeenkomstig voor andere handelingen van bestuursorganen
waartegen bezwaar of beroep is opengesteld. -/
@[artikel "6:1"]
def art6_1_hoofdstukken6En7Gelden (besluit andereHandelingMetRechtsmiddel : Bool) : Bool :=
  besluit || andereHandelingMetRechtsmiddel

/-- Art. 6:3: een beslissing over de procedure ter voorbereiding van een besluit, zoals de keuze voor afdeling 3.4. Er
is alleen bezwaar of beroep mogelijk als zij de belanghebbende los van het besluit zelf rechtstreeks treft. -/
@[artikel "6:3"]
def art6_3_vatbaar (voorbereidingsbeslissing treftRechtstreeks : Bool) : Bool :=
  !voorbereidingsbeslissing || treftRechtstreeks

/-! ## Het bezwaar- of beroepschrift (art. 6:5 en 6:6) -/

/-- Een bezwaar- of beroepschrift (art. 6:5). -/
@[artikel "6:5"]
structure Art6_5_Geschrift where
  ondertekend : Bool
  /-- Lid 1 onder a. -/
  naamEnAdres : Bool
  /-- Lid 1 onder b. -/
  dagtekening : Bool
  /-- Lid 1 onder c. -/
  omschrijvingBesluit : Bool
  /-- Lid 1 onder d. -/
  gronden : Bool
  /-- Lid 2: bij een beroepschrift hoort zo mogelijk een afschrift van het besluit. -/
  afschriftMogelijk : Bool := false
  afschrift : Bool := false
  /-- Lid 3: het stuk is in een vreemde taal en vertaling is noodzakelijk voor een goede behandeling (oordeel). -/
  vertalingNodig : Bool := false
  vertaling : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:5: het geschrift voldoet. Het afschrift van lid 2 geldt alleen bij beroep. -/
@[artikel "6:5" 1, artikel "6:5" 2, artikel "6:5" 3]
def Art6_5_Geschrift.voldoet (r : Rechtsmiddel) (g : Art6_5_Geschrift) : Bool :=
  g.ondertekend && g.naamEnAdres && g.dagtekening && g.omschrijvingBesluit && g.gronden &&
    (r == .bezwaar || !g.afschriftMogelijk || g.afschrift) && (!g.vertalingNodig || g.vertaling)

/-- Een verzuim en de kans om het te herstellen (art. 6:6). -/
@[artikel "6:6"]
structure Art6_6_Verzuim where
  /-- Onder a: niet voldaan aan art. 6:5 of een ander wettelijk vereiste, zoals het griffierecht. -/
  vereisteNietVervuld : Bool := false
  /-- Onder b: het geschrift is geheel of gedeeltelijk geweigerd op grond van art. 2:15. -/
  geweigerdArt2_15 : Bool := false
  /-- De indiener kreeg een termijn om het verzuim te herstellen. -/
  hersteltermijnGeboden : Bool
  hersteld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:6: het bezwaar of beroep kan niet-ontvankelijk worden verklaard. "Kan": het is geen plicht. -/
@[artikel "6:6"]
def Art6_6_Verzuim.kanNietOntvankelijk (v : Art6_6_Verzuim) : Bool :=
  (v.vereisteNietVervuld || v.geweigerdArt2_15) && v.hersteltermijnGeboden && !v.hersteld

/-- Zonder kans op herstel geen niet-ontvankelijkheid wegens een vormfout. -/
theorem art6_6_eerstHerstel (v : Art6_6_Verzuim) (h : v.hersteltermijnGeboden = false) :
    v.kanNietOntvankelijk = false := by simp [Art6_6_Verzuim.kanNietOntvankelijk, h]

/-! ## Toegang tot de bestuursrechter (art. 6:13) -/

/-- De stappen die aan beroep vooraf kunnen gaan (art. 6:13). -/
@[artikel "6:13"]
inductive Voorfase where
  /-- Zienswijzen volgens art. 3:15. -/
  | zienswijzen
  | bezwaar
  | administratiefBeroep
  /-- Er was geen voorfase, bijvoorbeeld bij rechtstreeks beroep. -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 6:13: beroep blijft mogelijk als de belanghebbende de voorfase heeft gebruikt, of als hem redelijkerwijs niet
te verwijten is dat hij dat niet deed. -/
@[artikel "6:13"]
def art6_13_beroepMogelijk (f : Voorfase) (gebruikt verwijtbaar : Bool) : Bool :=
  f == .geen || gebruikt || !verwijtbaar

/-! ## Ontvangst en doorzending (art. 6:14 en 6:15) -/

/-- Wat het ontvangende orgaan doet (art. 6:14). -/
@[artikel "6:14"]
structure Art6_14_Ontvangst where
  /-- Lid 1. -/
  schriftelijkBevestigd : Bool
  /-- Lid 2: zo spoedig mogelijk kennisgegeven aan het orgaan dat het bestreden besluit nam. -/
  kennisAanBestuursorgaan : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:14: de kennisgeving van lid 2 hoort alleen bij een beroepschrift; bij bezwaar is het orgaan hetzelfde. -/
@[artikel "6:14" 1, artikel "6:14" 2]
def Art6_14_Ontvangst.inOrde (r : Rechtsmiddel) (o : Art6_14_Ontvangst) : Bool :=
  o.schriftelijkBevestigd && (r == .bezwaar || o.kennisAanBestuursorgaan)

/-- Een stuk dat bij het verkeerde orgaan of in de verkeerde vorm is ingediend (art. 6:15). -/
@[artikel "6:15" 1, artikel "6:15" 2]
structure Art6_15_Verkeerd where
  /-- Lid 1: het orgaan of de rechter is onbevoegd. -/
  onbevoegd : Bool := false
  /-- Lid 2: een beroepschrift in plaats van een bezwaarschrift, of omgekeerd. -/
  verkeerdMiddel : Bool := false
  /-- Zo spoedig mogelijk doorgezonden aan het bevoegde orgaan. -/
  doorgezonden : Bool
  ontvangstdatumVermeld : Bool
  afzenderIngelicht : Bool
  deriving DecidableEq, Repr

/-- Art. 6:15 lid 1 en 2: aan de doorzendplicht is voldaan. -/
@[artikel "6:15" 1, artikel "6:15" 2]
def Art6_15_Verkeerd.voldaan (v : Art6_15_Verkeerd) : Bool :=
  !(v.onbevoegd || v.verkeerdMiddel) || (v.doorgezonden && v.ontvangstdatumVermeld && v.afzenderIngelicht)

/-! ## Werking, vertegenwoordiging, intrekking en afdoening -/

/-- Art. 6:16: het besluit werkt nog, ook al is er bezwaar of beroep. `werkt` is de uitkomst van `art3_40_werktOp`.
Schorsing volgt uit een ander voorschrift, of uit een voorlopige voorziening (art. 8:81). -/
@[artikel "6:16"]
def art6_16_werkt (werkt bezwaarOfBeroep schorsendeWerkingBijVoorschrift : Bool) : Bool :=
  werkt && !(bezwaarOfBeroep && schorsendeWerkingBijVoorschrift)

/-- Bezwaar maken schort op zichzelf niets op. -/
theorem art6_16_geenSchorsing (w b : Bool) : art6_16_werkt w b false = w := by cases w <;> cases b <;> rfl

/-- Art. 6:17: laat iemand zich vertegenwoordigen, dan krijgt in ieder geval de gemachtigde de stukken. -/
@[artikel "6:17"]
def art6_17_voldaan (vertegenwoordigd stukkenAanGemachtigde : Bool) : Bool := !vertegenwoordigd || stukkenAanGemachtigde

/-- Art. 6:21: intrekken kan schriftelijk, en tijdens het horen ook mondeling. -/
@[artikel "6:21" 1, artikel "6:21" 2]
def art6_21_ingetrokken (schriftelijk mondeling tijdensHoren : Bool) : Bool :=
  schriftelijk || (mondeling && tijdensHoren)

/-- Art. 6:22: een gebrekkig besluit kan in stand blijven als aannemelijk is dat belanghebbenden niet zijn benadeeld.
Dat geldt voor elke geschonden rechtsregel, ook een inhoudelijke. -/
@[artikel "6:22"]
def art6_22_magInStandBlijven (geschondenRegel aannemelijkNietBenadeeld : Bool) : Bool :=
  !geschondenRegel || aannemelijkNietBenadeeld

/-- Art. 6:23: staat tegen de beslissing op bezwaar of beroep beroep open, dan vermeldt de bekendmaking door wie, binnen
welke termijn en bij welk orgaan. Dat is dezelfde inhoud als art. 3:45 voor besluiten eist. -/
@[artikel "6:23" 1, artikel "6:23" 2]
def art6_23_voldaan (beroepOpen : Bool) (v : Option Rechtsmiddelverwijzing) : Bool := !beroepOpen || v.any (·.volledig)

/-- De rechtsmiddelen tegen een uitspraak (art. 6:24). -/
@[artikel "6:24"]
inductive Art6_24_Rechtsmiddel where
  | hogerBeroep | incidenteelHogerBeroep | cassatie | incidenteleCassatie
  deriving DecidableEq, Repr

/-- De artikelen van afdeling 6.2, voor zover art. 6:24 onderscheid maakt. -/
inductive Afdeling6_2 where
  /-- Art. 6:12: beroep tegen niet tijdig beslissen. -/
  | art6_12
  | overig
  deriving DecidableEq, Repr

/-- Art. 6:24: afdeling 6.2 geldt overeenkomstig bij hoger beroep en cassatie, behalve art. 6:12. -/
@[artikel "6:24"]
def art6_24_geldt (_m : Art6_24_Rechtsmiddel) (a : Afdeling6_2) : Bool := a != .art6_12

end Wetgeving.Awb
