import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Overeenkomst

/-!
# Burgerlijk Wetboek Boek 6: aanbod en aanvaarding, vorm, dwaling

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 6:213 lid 2 en 6:216: bij een meerpartijenovereenkomst of een andere
meerzijdige vermogensrechtelijke handeling kan de strekking van de regeling,
in verband met de aard van de handeling, aan toepassing in de weg staan. -/
@[artikel "6:213" 2, artikel "6:216"]
def art6_213_en_216_regels (r : Rechtshandeling) (aantalPartijen : Nat)
    (verbintenisAangegaan vermogensrechtelijk strekkingVerzetZich : Bool) : Bool :=
  if art6_213_overeenkomst r verbintenisAangegaan then aantalPartijen ≤ 2 || !strekkingVerzetZich
  else r.zijdigheid == .meerzijdig && vermogensrechtelijk && !strekkingVerzetZich

/-- Art. 6:214 lid 1–3: een standaardregeling bindt een toepasselijke
beroeps- of bedrijfsovereenkomst na aanwijzing bij AMvB, vaststelling door de
benoemde commissie, koninklijke goedkeuring en bekendmaking met het besluit. -/
@[artikel "6:214" 1, artikel "6:214" 2, artikel "6:214" 3]
def art6_214_geldt (bedrijfOfBeroep soortEnSectorAangewezen commissieBenoemdEnBesluit
    goedgekeurd afgekondigdMetGoedkeuring : Bool) : Bool :=
  bedrijfOfBeroep && soortEnSectorAangewezen && commissieBenoemdEnBesluit && goedgekeurd && afgekondigdMetGoedkeuring

/-- Art. 6:214 lid 4 en 5: de standaardregeling wijkt van de wet af waar dat
bij overeenkomst kan of de wet het anders bepaalt. Partijen mogen afwijken van
de regeling met inachtneming van een voorgeschreven vorm. -/
@[artikel "6:214" 4, artikel "6:214" 5]
def art6_214_afwijkingen (wetLaatContractueleAfwijkingToe specifiekeWettelijkeRegel : Bool)
    (wettelijkAfwijkendOordeel : Bool) (voorgeschrevenVormVoldaan : Bool) : Bool × Bool :=
  (if specifiekeWettelijkeRegel then wettelijkAfwijkendOordeel else wetLaatContractueleAfwijkingToe,
    voorgeschrevenVormVoldaan)

/-- Art. 6:215: regels voor meer dan één bijzondere soort overeenkomst werken
naast elkaar, behalve voor zover onverenigbaar of ongeschikt naar strekking. -/
@[artikel "6:215"]
def art6_215_toepasselijk (aanBeideOmschrijvingenVoldaan onverenigbaar strekkingVerzetZich : Bool) : Bool :=
  aanBeideOmschrijvingenVoldaan && !onverenigbaar && !strekkingVerzetZich

/-- Bekendmaking is een zelfstandige eis. Samenloop van twee soorten
overeenkomst is mogelijk zolang de betrokken regels zich verdragen. -/
theorem art6_213_tot_216_samenloop :
    let r : Rechtshandeling := { zijdigheid := .meerzijdig, gebreken := [] }
    art6_213_en_216_regels r 3 true true true = false ∧
    art6_213_en_216_regels r 2 false true false = true ∧
    art6_214_geldt true true true true false = false ∧
    art6_214_geldt true true true true true = true ∧
    art6_214_afwijkingen true true false false = (false, false) ∧
    art6_215_toepasselijk true false false = true ∧ art6_215_toepasselijk true true false = false := by decide

/-- Art. 6:218: voor de geldigheid van een aanbod gelden de regels voor
meerzijdige rechtshandelingen. -/
@[artikel "6:218"]
def art6_218_geldigheid (gebreken : List Gebrek) : Geldigheid :=
  ({ zijdigheid := .meerzijdig, gebreken := gebreken } : Rechtshandeling).geldigheid

/-- Art. 6:217 lid 1 en 6:224: een werkende aanvaarding van een bestaand aanbod
doet de overeenkomst ontstaan. Voor een voor risico van de aanbieder vertraagde
aanvaarding volgt de datum uit art. 3:37 lid 3 en 5. -/
@[artikel "6:217" 1, artikel "6:224"]
def art6_217_totstandgekomen (aanbodNogOpen : Bool) (aanvaarding : Bezorging) : Option Dag :=
  if aanbodNogOpen then aanvaarding.werktOp else none

/-- Art. 6:217 lid 2: de regels van art. 6:219–225 gelden, behoudens een
afwijkende rechtshandeling, een afwijkend aanbod of een gewoonte. -/
@[artikel "6:217" 2]
def art6_217_standaardregel (art219_tot_225 : Bool) (afwijkendeRegel : Option Bool) : Bool :=
  afwijkendeRegel.getD art219_tot_225

/-- Art. 6:219 lid 1 en 3: een aanvaardingstermijn, een uit het aanbod blijkende
onherroepelijkheid of een optiebeding verhindert herroeping. -/
@[artikel "6:219" 1, artikel "6:219" 3]
def art6_219_onherroepelijk (termijn onherroepelijkUitAanbod optiebeding : Bool) : Bool :=
  termijn || onherroepelijkUitAanbod || optiebeding

/-- Art. 6:219 lid 2: elders al aanvaard of verzonden is te laat voor gewone
herroeping. Een uitdrukkelijk vrijblijvend aanbod kan ook onverwijld na
aanvaarding worden herroepen. Het tijdstip van verzending wordt afzonderlijk vastgesteld. -/
@[artikel "6:219" 2]
def art6_219_magHerroepen (onherroepelijk alAanvaard aanvaardingVerzonden vrijblijvend
    onverwijldNaAanvaarding : Bool) : Bool :=
  !onherroepelijk && ((!alAanvaard && !aanvaardingVerzonden) ||
    (vrijblijvend && alAanvaard && onverwijldNaAanvaarding))

/-- Een aanbod is bij bedrog vernietigbaar. Een optiebeding verhindert
herroeping en bij een gewoon aanbod is verzending van de aanvaarding genoeg
om herroeping te blokkeren. -/
theorem art6_218_en_219_aanbod :
    art6_218_geldigheid [.bedrog] = .vernietigbaar ∧
    art6_219_magHerroepen (art6_219_onherroepelijk false false true) false false false false = false ∧
    art6_219_magHerroepen false false true false false = false ∧
    art6_219_magHerroepen false true true true true = true ∧
    art6_217_standaardregel true (some false) = false := by decide

/-- Art. 6:220: een uitloving voor bepaalde tijd kan om gewichtige redenen
worden gewijzigd of herroepen. Wie op grond van de uitloving al begon, kan een
door de rechter bepaalde billijke schadeloosstelling krijgen. -/
@[artikel "6:220" 1, artikel "6:220" 2]
def art6_220_uitloving (bepaaldeDuur gewichtigeRedenen gewijzigdOfHerroepen begonnenDoorUitloving : Bool)
    (rechterKentToe : Option Nat) : Bool × Nat :=
  let mag := bepaaldeDuur && gewichtigeRedenen
  (mag, if mag && gewijzigdOfHerroepen && begonnenDoorUitloving then rechterKentToe.getD 0 else 0)

/-- Art. 6:221 en 6:222: het aanbod vervalt door verwerping, bij mondeling aanbod
door uitblijven van directe aanvaarding en bij schriftelijk aanbod na redelijke
tijd. Overlijden, onbekwaamheid of verlies van bevoegdheid door bewind zijn geen
zelfstandige vervalgronden. -/
@[artikel "6:221" 1, artikel "6:221" 2, artikel "6:222"]
def art6_221_aanbodVervallen (verworpen schriftelijk onmiddellijk redelijkeTijd
    _overleden _onbekwaam _onderBewind : Bool) : Bool :=
  verworpen || !(if schriftelijk then redelijkeTijd else onmiddellijk)

/-- Art. 6:223 lid 1 en 2: de aanbieder kan de te late aanvaarding onverwijld
accepteren. Als de wederpartij de te late ontvangst kennelijk niet hoefde te
begrijpen, geldt omgekeerd aanvaarding tenzij de aanbieder onverwijld protesteert. -/
@[artikel "6:223" 1, artikel "6:223" 2]
def art6_223_geldtAlsTijdig (tijdig onverwijldGeaccepteerd wistOfMoestBegrijpenOnduidelijkheid
    onverwijldVervalGemeld : Bool) : Bool :=
  tijdig || onverwijldGeaccepteerd || (wistOfMoestBegrijpenOnduidelijkheid && !onverwijldVervalGemeld)

/-- Het overlijden veroorzaakt geen verval van een schriftelijk aanbod dat nog
binnen redelijke tijd ligt. Bij een te late maar kennelijk verschoonbare aanvaarding
moet de aanbieder direct laten weten dat hij het aanbod als vervallen beschouwt. -/
theorem art6_220_tot_223_herroepingEnTijd :
    art6_220_uitloving true true true true (some 500) = (true, 500) ∧
    art6_220_uitloving true false true true (some 500) = (false, 0) ∧
    art6_221_aanbodVervallen false true false true true true true = false ∧
    art6_221_aanbodVervallen false false false true false false false = true ∧
    art6_223_geldtAlsTijdig false false true false = true ∧
    art6_223_geldtAlsTijdig false false true true = false := by decide

/-- De aanvaarding die voor risico van de aanbieder onderweg vertraagde,
bindt op de dag waarop die hem zonder vertraging had bereikt. -/
theorem art6_224_vertraagd (d : Dag) :
    art6_217_totstandgekomen true ⟨some (d + 1), d, true, none⟩ = some d ∧
    art6_217_totstandgekomen true ⟨some (d + 1), d, false, none⟩ = some (d + 1) ∧
    art6_217_totstandgekomen false ⟨some (d + 1), d, true, none⟩ = none := by
  simp [art6_217_totstandgekomen, Bezorging.werktOp, Nat.min_eq_left (Nat.le_succ d)]

/-- Art. 6:225 lid 1–3: afwijking op een wezenlijk punt is een tegenaanbod.
Bij een ondergeschikt punt geldt de aanvaarding behoudens onverwijld bezwaar.
Een enkele tweede verwijzing naar algemene voorwaarden blijft zonder gevolg. -/
@[artikel "6:225" 1, artikel "6:225" 2, artikel "6:225" 3]
def art6_225_aanvaarding (wijktAf ondergeschikt onverwijldBezwaar tweedeVerwijzing
    eersteUitdrukkelijkAfgewezen : Bool) : Bool × Bool :=
  (!wijktAf || (ondergeschikt && !onverwijldBezwaar),
    tweedeVerwijzing && eersteUitdrukkelijkAfgewezen)

/-- Een stilzwijgende tweede verwijzing werkt niet. Een aanvaarding met een
klein verschil kan werken, tenzij de aanbieder onverwijld bezwaar maakt. -/
theorem art6_225_afwijkend :
    art6_225_aanvaarding false false false true false = (true, false) ∧
    art6_225_aanvaarding true true false true true = (true, true) ∧
    art6_225_aanvaarding true true true false false = (false, false) ∧
    art6_225_aanvaarding true false false false false = (false, false) := by decide

/-- Art. 6:226 en 6:227: de prestaties moeten bepaalbaar zijn. Het wettelijke
schriftelijkheidsvereiste beschermt ook bij de verplichting om het contract te sluiten, als
de beschermde partij zich daartoe verbindt, behoudens afwijkende strekking. -/
@[artikel "6:226", artikel "6:227"]
def art6_226_en_227_vereisten (bepaalbaar schriftelijkVereist voorovereenkomst
    beschermdePartijVerbindtZich strekkingAnders : Bool) (vorm : Verklaringsvorm) : Bool :=
  let vormGeldt := schriftelijkVereist && (!voorovereenkomst || (beschermdePartijVerbindtZich && !strekkingAnders))
  bepaalbaar && vorm.voldoet vormGeldt

/-- De wettelijk beschermde partij kan zich ook in een voorovereenkomst niet
mondeling binden, en een schriftelijke overeenkomst herstelt onbepaalbare
prestaties niet. -/
theorem art6_226_en_227_voorovereenkomst :
    art6_226_en_227_vereisten true true true true false .mondeling = false ∧
    art6_226_en_227_vereisten true true true false false .mondeling = true ∧
    art6_226_en_227_vereisten false true false true false .schriftelijk = false := by decide

/-- Art. 6:228 lid 1: verkeerde inlichting, geschonden mededelingsplicht of
een gedeelde dwaling. De feiten rond wetenschap en verwachting zijn invoer. -/
@[artikel "6:228" 1]
inductive OorzaakDwaling where
  | inlichting (mochtZelfdeUitkomstVerwachten : Bool)
  | verzwegen (hadMoetenInlichten : Bool)
  | wederzijds (moestBelangJuisteVoorstellingBegrijpen : Bool)

/-- Art. 6:228 lid 1 en 2: vernietigbaarheid wegens dwaling vereist dat bij
juiste voorstelling niet zou zijn gesloten, een wettelijke grond, en geen
uitsluitend toekomstige omstandigheid of risico voor de dwalende. -/
@[artikel "6:228" 1, artikel "6:228" 2]
def OorzaakDwaling.gevolg (o : OorzaakDwaling) (nietGeslotenBijJuisteVoorstelling
    uitsluitendToekomst voorRekeningDwalende : Bool) : Geldigheid :=
  let grond := match o with
    | .inlichting verwachting => !verwachting
    | .verzwegen inlichtplicht => inlichtplicht
    | .wederzijds belang => belang
  if nietGeslotenBijJuisteVoorstelling && !uitsluitendToekomst && !voorRekeningDwalende && grond then .vernietigbaar
  else .geldig

/-- Art. 6:229: een overeenkomst die op een ontbrekende rechtsverhouding
voortbouwt is vernietigbaar, tenzij het ontbreken voor rekening komt van de
partij die dat inroept. -/
@[artikel "6:229"]
def art6_229_gevolg (bouwtVoort rechtsverhoudingOntbreekt voorEigenRekening : Bool) : Geldigheid :=
  if bouwtVoort && rechtsverhoudingOntbreekt && !voorEigenRekening then .vernietigbaar else .geldig

/-- Art. 6:230: een tijdig afdoend herstelvoorstel laat de bevoegdheid tot
vernietiging vervallen. Ook kan de rechter op verlangen van een partij de
gevolgen wijzigen om het nadeel op te heffen. -/
@[artikel "6:230" 1, artikel "6:230" 2]
def art6_230_gevolgen (gebrekVolgens228Of229 : Geldigheid) (tijdigAfdoendVoorstel
    partijVerlangtWijziging rechterWijzigtAfdoende : Bool) : Bool × Bool :=
  let vernietigbaar := gebrekVolgens228Of229 == .vernietigbaar && !tijdigAfdoendVoorstel
  let gewijzigd := vernietigbaar && partijVerlangtWijziging && rechterWijzigtAfdoende
  (vernietigbaar && !gewijzigd, gewijzigd)

/-- Bij een causale dwaling door een onjuiste inlichting vervalt vernietigbaarheid
na afdoend tijdig herstel. Bij een ontbrekende onderliggende rechtsverhouding kan
de rechter de gevolgen wijzigen op verlangen van één partij. -/
theorem art6_228_tot_230_dwalingEnHerstel :
    let dwaling := (OorzaakDwaling.inlichting false).gevolg true false false
    dwaling = .vernietigbaar ∧
    (OorzaakDwaling.inlichting false).gevolg true true false = .geldig ∧
    art6_230_gevolgen dwaling true false false = (false, false) ∧
    art6_230_gevolgen dwaling false false false = (true, false) ∧
    art6_230_gevolgen (art6_229_gevolg true true false) false true true = (false, true) := by decide

end Wetgeving.BurgerlijkWetboek
