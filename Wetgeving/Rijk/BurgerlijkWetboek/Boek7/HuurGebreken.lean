import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verrekening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurHuurder

/-!
# Burgerlijk Wetboek Boek 7, titel 4, afdeling 1 en 2: vruchten en de verplichtingen van de verhuurder (art. 7:201–7:211 en 7:241)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Een `Huurgebrek` (art. 7:204) geeft de huurder drie dingen: herstel (art. 7:206), een lagere huur (art. 7:207) en soms schadevergoeding (art. 7:208). Alleen het laatste vraagt iets van de verhuurder zelf. Bedragen in centen.
De vervaltermijn voor huurvermindering bij woonruimte (art. 7:257) staat in `Huurprijs.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Huur van een recht, en vruchten (art. 7:201 lid 2 en 7:202) -/

/-- De afdelingen van titel 4. -/
@[artikel "7:201" 2]
inductive Huurafdeling where
  | algemeen | verhuurder | huurder | overgangEnEinde | woonruimte | bedrijfsruimte
  deriving DecidableEq, Repr

/-- Art. 7:201 lid 2: geldt de afdeling ook voor de huur van een vermogensrecht, zoals een licentie? De eerste vier, tenzij hun strekking of de aard van het recht zich verzet. -/
@[artikel "7:201" 2]
def Huurafdeling.geldtVoorRecht (a : Huurafdeling) (verzet : Bool) : Bool := !verzet && match a with
  | .algemeen | .verhuurder | .huurder | .overgangEnEinde => true
  | .woonruimte | .bedrijfsruimte => false

/-- **Wie een recht huurt, krijgt wel de gebrekenregels maar nooit huurbescherming.** -/
theorem art7_201_recht (v : Bool) : Huurafdeling.verhuurder.geldtVoorRecht false = true ∧ Huurafdeling.overgangEnEinde.geldtVoorRecht false = true ∧ Huurafdeling.woonruimte.geldtVoorRecht v = false ∧
    Huurafdeling.bedrijfsruimte.geldtVoorRecht v = false ∧ Huurafdeling.huurder.geldtVoorRecht true = false := by cases v <;> decide

/-- Art. 7:202: van wie is een afgescheiden vrucht? Heeft de huurder recht op de vruchten, dan is dat vanaf de ingang van de huur een genotsrecht (art. 5:17). -/
@[artikel "7:202"]
def art7_202_vruchtVan (eigenaar huurder : String) (rechtOpVruchten : Bool) (ingang afgescheiden : Dag) : Option String :=
  vruchtVan eigenaar (if rechtOpVruchten && decide (ingang ≤ afgescheiden) then some huurder else none) true

/-- Art. 7:202: het deel van een burgerlijke vrucht dat de huurder krijgt, "van dag tot dag berekend". `eerste`: de eerste dag waarover zij loopt, `dagen`: hoeveel dagen; naar beneden afgerond. -/
@[artikel "7:202"]
def art7_202_burgerlijk (bedrag : Nat) (eerste dagen ingang : Nat) : Nat := bedrag * min dagen (eerste + dagen - ingang) / dagen

/-- **De appels van vóór de huur zijn van de eigenaar, die van daarna van de huurder.** Van een opbrengst over dertig dagen krijgt wie op de elfde dag begint, twintig dagen. Zonder recht op de vruchten krijgt hij niets. -/
theorem art7_202_appels (e h : String) (i : Dag) : art7_202_vruchtVan e h true i i = some h ∧ art7_202_vruchtVan e h true (i + 1) i = some e ∧ art7_202_vruchtVan e h false i i = some e ∧
    art7_202_burgerlijk 3000 100 30 110 = 2000 ∧ art7_202_burgerlijk 3000 100 30 100 = 3000 ∧ art7_202_burgerlijk 3000 100 30 130 = 0 ∧ art7_202_burgerlijk 3000 100 30 50 = 3000 := by
  simp [art7_202_vruchtVan, vruchtVan, Vruchtsoort.zelfstandig, art7_202_burgerlijk, Nat.not_succ_le_self]

/-! ## Ter beschikking stellen en gebreken (art. 7:203, 7:204 en 7:241) -/

/-- Art. 7:203: schiet de verhuurder tekort omdat hij de zaak, of een deel, niet ter beschikking stelt of laat? Alleen voor zover dat voor het overeengekomen gebruik nodig is. -/
@[artikel "7:203"]
def art7_203_tekort (terBeschikking nodigVoorGebruik : Bool) : Bool := !terBeschikking && nodigVoorGebruik

/-- **De verhuurder die ook eigenaar is, kan de woning niet terugpakken zolang de huur loopt, en een zolder die niet nodig is voor het wonen mag hij gesloten houden.** -/
theorem art7_203_zolder (t : Bool) : art7_203_tekort false true = true ∧ art7_203_tekort false false = false ∧ art7_203_tekort true t = false ∧ art5_2_kanOpeisen true (huurderstitel false) = false := by cases t <;> decide

/-- Waardoor de huurder minder genot heeft (art. 7:204 lid 2 en 3). -/
@[artikel "7:204" 2, artikel "7:204" 3]
inductive Huurgebreksoort where
  /-- Een staat of eigenschap van de zaak, zoals schimmel. -/
  | staat
  /-- Een andere omstandigheid, zoals een vergunning die ontbreekt. -/
  | omstandigheid
  /-- Een derde stoort hem feitelijk, beweert een recht te hebben, of beide. -/
  | derde (feitelijkeStoornis beweringVanRecht : Bool)
  deriving DecidableEq, Repr

/-- Een mogelijk gebrek. -/
@[artikel "7:204" 2, artikel "7:204" 3, artikel "7:241"]
structure Huurgebrek where
  soort : Huurgebreksoort := .staat
  /-- De zaak geeft daardoor niet het genot dat een huurder bij het aangaan mocht verwachten van een goed onderhouden zaak van die soort. -/
  minderGenot : Bool := true
  /-- Art. 7:241: bij woonruimte aangewezen als gebrek, bij algemene maatregel van bestuur (nog niet in Lean). -/
  aangewezen : Bool := false
  aanHuurderToeTeRekenen : Bool := false
  /-- Een kleine herstelling die art. 7:217 aan de huurder oplegt. -/
  kleineHerstelling : Bool := false
  /-- De schade waaruit het gebrek bestaat of voortkomt, als de huurder daarvoor aansprakelijk kan zijn (art. 7:218). -/
  schade : Option Huurschade := none
  /-- Herstel is onmogelijk. -/
  onmogelijk : Bool := false
  /-- Herstel kost meer dan redelijkerwijs van de verhuurder is te vergen. -/
  teDuur : Bool := false
  deriving DecidableEq, Repr

namespace Huurgebrek

/-- Art. 7:204 lid 2 en 3 en 7:241: is dit een gebrek? "Een andere niet aan de huurder toe te rekenen omstandigheid": door het woord "andere" geldt dat hier ook voor de staat van de zaak. Een buur die alleen overlast geeft of alleen een recht beweert, is geen gebrek. -/
@[artikel "7:204" 2, artikel "7:204" 3, artikel "7:241"]
def isGebrek (g : Huurgebrek) : Bool := g.aangewezen || (g.minderGenot && !g.aanHuurderToeTeRekenen && match g.soort with
  | .staat | .omstandigheid => true
  | .derde stoornis bewering => stoornis && bewering)

/-- Komt het gebrek voor rekening van de huurder: een kleine herstelling (art. 7:217) of eigen aansprakelijkheid (art. 7:218)? -/
@[artikel "7:206" 2, artikel "7:207" 2]
def voorHuurder (g : Huurgebrek) : Bool := g.kleineHerstelling || g.schade.any (·.aansprakelijk)

/-- Art. 7:206 lid 1 en 2: moet de verhuurder het gebrek op verlangen van de huurder verhelpen? -/
@[artikel "7:204" 1, artikel "7:206" 1, artikel "7:206" 2]
def verhelpen (g : Huurgebrek) (verlangd : Bool := true) : Bool := verlangd && g.isGebrek && !g.voorHuurder && !g.onmogelijk && !g.teDuur

/-- **Lawaai van de buren is geen gebrek, tenzij zij beweren dat zij er recht op hebben.** Een bewering zonder lawaai is het ook niet. -/
theorem art7_204_buren (b : Bool) : ({ soort := .derde true false } : Huurgebrek).isGebrek = false ∧ ({ soort := .derde false b } : Huurgebrek).isGebrek = false ∧ ({ soort := .derde true true } : Huurgebrek).isGebrek = true ∧
    ({ soort := .omstandigheid } : Huurgebrek).isGebrek = true ∧ ({ minderGenot := false } : Huurgebrek).isGebrek = false ∧ ({ minderGenot := false, aangewezen := true } : Huurgebrek).isGebrek = true := by cases b <;> decide

/-- **De huurder krijgt geen herstel van wat hij zelf kapotmaakte, een kras waarvan niemand de oorzaak weet inbegrepen.** Brandschade zonder bewezen schuld moet de verhuurder wel herstellen, want daarvoor is de huurder niet aansprakelijk. Zonder verzoek hoeft hij niets. -/
theorem art7_206_kras (g : Huurgebrek) : ({ schade := some {} } : Huurgebrek).verhelpen = false ∧ ({ schade := some { brand := true } } : Huurgebrek).verhelpen = true ∧ ({ kleineHerstelling := true } : Huurgebrek).verhelpen = false ∧
    ({ teDuur := true } : Huurgebrek).verhelpen = false ∧ ({ onmogelijk := true } : Huurgebrek).verhelpen = false ∧ g.verhelpen false = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  simp [verhelpen]

/-- **Of een zelf veroorzaakte beschadiging "gebrek" heet, maakt voor herstel niet uit.** Wie het woord "andere" anders leest, komt bij art. 7:206 lid 2 op hetzelfde uit zolang de huurder aansprakelijk is. -/
theorem art7_204_lezing (g : Huurgebrek) (s : Huurschade) (h : g.schade = some s) (hs : s.aansprakelijk = true) (t : Bool) : ({ g with aanHuurderToeTeRekenen := t } : Huurgebrek).verhelpen = false := by
  simp [verhelpen, voorHuurder, h, hs]

end Huurgebrek

/-! ## Zelf herstellen en huurvermindering (art. 7:206 lid 3 en 7:207) -/

/-- Art. 7:206 lid 3: is de verhuurder in verzuim (art. 6:81), dan mag de huurder zelf herstellen en de redelijke kosten verhalen. `herstel`: de verbintenis van art. 7:206 lid 1. -/
@[artikel "7:206" 3]
def art7_206_verhaal (g : Huurgebrek) (herstel : Tekortkoming) (op : Dag) (kosten redelijkeKosten : Nat) : Nat := if g.verhelpen && herstel.inVerzuim op then min kosten redelijkeKosten else 0

/-- Art. 7:206 lid 3: wat van de huur overblijft als de huurder de kosten daarvan aftrekt: gewone verrekening (art. 6:127). -/
@[artikel "7:206" 3]
def art7_206_huurNaAftrek (huur verhaal : Nat) : Nat := (art6_127_lid1_rest ⟨true, true, true, true, false⟩ true huur verhaal).1

/-- **Eerst een brief met een redelijke termijn, dan pas zelf de loodgieter bellen.** Op 2 maart 2026 geschreven, termijn tot en met 16 maart: vanaf 17 maart kan de huurder de rekening van de huur aftrekken, tot wat redelijk was. Een telefoontje brengt de verhuurder niet in verzuim. -/
theorem art7_206_loodgieter : let brief := Datum.nr ⟨2026, 3, 2⟩; let termijn := Datum.nr ⟨2026, 3, 16⟩
    let herstel (v : Verklaringsvorm) : Tekortkoming := { opeisbaar := brief, oorzaak := { schuld := true }, gronden := [.ingebrekestelling (.aanmaning v ⟨some brief, brief, false, none⟩ termijn true)] }
    art7_206_verhaal {} (herstel .schriftelijk) (termijn + 1) 60000 45000 = 45000 ∧ art7_206_verhaal {} (herstel .schriftelijk) termijn 60000 45000 = 0 ∧ art7_206_verhaal {} (herstel .mondeling) (termijn + 1) 60000 45000 = 0 ∧
    art7_206_verhaal { teDuur := true } (herstel .schriftelijk) (termijn + 1) 60000 45000 = 0 ∧ art7_206_huurNaAftrek 80000 45000 = 35000 ∧ art7_206_huurNaAftrek 40000 45000 = 0 := by decide +kernel

/-- Wat er met een gebrek gebeurde (art. 7:207 lid 1). -/
@[artikel "7:207" 1]
structure Gebrekverloop where
  /-- De dag waarop de huurder het behoorlijk aan de verhuurder meldde. -/
  gemeld : Option Dag := none
  /-- De dag waarop het al genoeg bekend was om er iets aan te doen. -/
  bekend : Option Dag := none
  verholpen : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:207 lid 1: de eerste dag waarover de huur lager is. Leeskeuze: van melding en bekendheid telt de vroegste. -/
@[artikel "7:207" 1]
def Gebrekverloop.vanaf (v : Gebrekverloop) : Option Dag := eerste v.gemeld v.bekend

/-- Art. 7:207 lid 1: het aantal dagen vóór dag `op` met een lagere huur. De dag van het herstel telt niet mee. -/
@[artikel "7:207" 1]
def Gebrekverloop.dagen (v : Gebrekverloop) (op : Dag) : Nat := v.vanaf.elim 0 fun d => v.verholpen.elim op (min op) - d

/-- Art. 7:207: de vermindering tot dag `op`, evenredig aan het gemiste genot (`procent`). Schuld van de verhuurder is niet nodig, en ook niet dat hij het gebrek moet verhelpen. -/
@[artikel "7:207" 1, artikel "7:207" 2]
def Huurgebrek.vermindering (g : Huurgebrek) (v : Gebrekverloop) (op : Dag) (huurPerDag procent : Nat) : Nat :=
  if g.isGebrek && !g.voorHuurder then v.dagen op * huurPerDag * min procent 100 / 100 else 0

/-- **Zwijgen kost geld: wie pas na een maand meldt, krijgt over die maand niets terug**, tenzij de verhuurder het al wist. En wat hij door dat zwijgen nog erger maakt, betaalt hij zelf (art. 7:222). -/
theorem art7_207_melden (d s : Nat) : ({} : Huurgebrek).vermindering { gemeld := some (d + 30) } (d + 40) 3000 50 = 15000 ∧ ({} : Huurgebrek).vermindering { gemeld := some (d + 30), bekend := some d } (d + 40) 3000 50 = 60000 ∧
    ({} : Huurgebrek).vermindering { gemeld := some d, verholpen := some (d + 10) } (d + 40) 3000 50 = 15000 ∧ ({} : Huurgebrek).vermindering {} (d + 40) 3000 50 = 0 ∧ art7_222_vergoeding false s = s ∧ art7_222_vergoeding true s = 0 := by
  have h1 : d + 40 - (d + 30) = 10 := by omega
  have h2 : d + 40 - d = 40 := by omega
  have h3 : min (d + 30) d = d := by omega
  simp [Huurgebrek.vermindering, Gebrekverloop.dagen, Gebrekverloop.vanaf, eerste, Huurgebrek.isGebrek, Huurgebrek.voorHuurder, art7_222_vergoeding, h1, h2, h3]

/-- **Is herstel onmogelijk of te duur, dan hoeft de verhuurder niets te doen, maar krijgt hij wel minder huur.** -/
theorem art7_207_zonderHerstel (v : Gebrekverloop) (op : Dag) (h p : Nat) : let g : Huurgebrek := { teDuur := true }
    g.verhelpen = false ∧ g.vermindering v op h p = ({} : Huurgebrek).vermindering v op h p ∧ ({ kleineHerstelling := true } : Huurgebrek).vermindering v op h p = 0 ∧ ({ schade := some {} } : Huurgebrek).vermindering v op h p = 0 := by
  refine ⟨by decide, rfl, ?_, ?_⟩ <;> simp [Huurgebrek.vermindering, Huurgebrek.voorHuurder, Huurschade.aansprakelijk, Huurschade.vermoed]

/-! ## Schadevergoeding en ontbinding (art. 7:205, 7:208 en 7:210) -/

/-- Wat de verhuurder met het gebrek te maken heeft (art. 7:208 en 7:209). -/
@[artikel "7:208", artikel "7:209"]
inductive Gebrekherkomst where
  /-- Ontstaan na het aangaan van de huur. -/
  | later (aanVerhuurderToeTeRekenen : Bool)
  /-- Aanwezig bij het aangaan. `toegezegdAfwezig`: de verhuurder zei dat de zaak het gebrek niet had. -/
  | bijAangaan (kende hadBehorenTeKennen toegezegdAfwezig : Bool)
  deriving DecidableEq, Repr

/-- Kende de verhuurder het gebrek bij het aangaan, of had hij het moeten kennen? -/
@[artikel "7:208", artikel "7:209"]
def Gebrekherkomst.bekendBijAangaan : Gebrekherkomst → Bool
  | .bijAangaan k b _ => k || b
  | .later _ => false

/-- Art. 7:208: moet de verhuurder de schade door het gebrek vergoeden? -/
@[artikel "7:208"]
def Huurgebrek.schadevergoeding (g : Huurgebrek) (h : Gebrekherkomst) : Bool := g.isGebrek && (h.bekendBijAangaan || match h with
  | .later toe => toe
  | .bijAangaan _ _ toegezegd => toegezegd)

/-- **Een verborgen gebrek uit de bouwtijd kost de verhuurder huur (art. 7:207), maar geen schadevergoeding**, tenzij hij het had moeten kennen of zei dat alles in orde was. -/
theorem art7_208_verborgen : let g : Huurgebrek := {}
    g.verhelpen = true ∧ g.vermindering { gemeld := some 100 } 130 3000 50 = 45000 ∧ g.schadevergoeding (.bijAangaan false false false) = false ∧ g.schadevergoeding (.bijAangaan false false true) = true ∧ g.schadevergoeding (.bijAangaan false true false) = true ∧
    g.schadevergoeding (.bijAangaan true false false) = true ∧ g.schadevergoeding (.later false) = false ∧ g.schadevergoeding (.later true) = true := by decide

/-- Is dit voor art. 7:210 een gebrek? Ook als de huurder ervoor aansprakelijk is. Leeskeuze: art. 7:206 lid 2 en 7:207 lid 2 spreken van "gebreken voor het ontstaan waarvan de huurder jegens de verhuurder aansprakelijk is", en art. 7:210 lid 2 van de schadeplicht "van een der partijen ter zake van een gebrek".
Andere lezing: wat aan de huurder is toe te rekenen, is volgens art. 7:204 lid 2 nooit een gebrek (`isGebrek`); dan kan na een brand door de huurder niemand op grond van art. 7:210 ontbinden en heeft "een der partijen" weinig betekenis. -/
@[artikel "7:210" 1, artikel "7:210" 2]
def Huurgebrek.gebrekVoor210 (g : Huurgebrek) : Bool := g.isGebrek || (g.schade.any (·.aansprakelijk) && { g with aanHuurderToeTeRekenen := false }.isGebrek)

/-- Art. 7:210 lid 1: mogen huurder én verhuurder de huur buiten de rechter om ontbinden (art. 6:267)? Alleen als de verhuurder het gebrek niet hoeft te verhelpen en er van het genot niets over is. -/
@[artikel "7:210" 1]
def Huurgebrek.beidenOntbinden (g : Huurgebrek) (genotGeheelOnmogelijk : Bool) : Bool := g.gebrekVoor210 && !g.verhelpen && genotGeheelOnmogelijk

/-- Waardoor de huur na een gebrek eindigde. -/
@[artikel "7:210" 1, artikel "7:210" 2, artikel "7:279" 3]
inductive Gebreksontbinding where
  | geen
  /-- Een van beiden ontbond volgens art. 7:210 lid 1. -/
  | art210 (genotGeheelOnmogelijk : Bool)
  /-- De huurder van woonruimte ontbond volgens art. 7:279 (`art7_279_ontbinden`). -/
  | art279
  /-- Bijvoorbeeld wegens een tekortkoming; dan geldt art. 6:277 en niet dit lid. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 7:210 lid 2 en 7:279 lid 3: de schade door "het eindigen van de huur ingevolge lid 1" die bij de schadevergoeding hoort. -/
@[artikel "7:210" 2, artikel "7:279" 3]
def Huurgebrek.eindeschade (g : Huurgebrek) (o : Gebreksontbinding) (doorEinde : Nat) : Nat := match o with
  | .art210 genot => if g.beidenOntbinden genot then doorEinde else 0
  | .art279 => doorEinde
  | .geen | .anders => 0

/-- Art. 7:208, 7:210 lid 2 en 7:279 lid 3: wat de verhuurder vergoedt, met de schade doordat de huur eindigt. -/
@[artikel "7:208", artikel "7:210" 2, artikel "7:279" 3]
def Huurgebrek.schadebedrag (g : Huurgebrek) (h : Gebrekherkomst) (doorGebrek doorEinde : Nat) (o : Gebreksontbinding) : Nat := if g.schadevergoeding h then doorGebrek + g.eindeschade o doorEinde else 0

/-- Art. 7:210 lid 2 en 7:279 lid 3: wat de huurder vergoedt, met de schade doordat de huur eindigt: "een der partijen" kan ook de huurder zijn. Hij is aansprakelijk voor het ontstaan (art. 7:218 en 7:219), of hij meldde het gebrek niet onverwijld (art. 7:222); in dat laatste geval zijn de bedragen de schade door dat zwijgen. -/
@[artikel "7:210" 2, artikel "7:218" 1, artikel "7:222", artikel "7:279" 3]
def Huurgebrek.schadebedragHuurder (g : Huurgebrek) (doorGebrek doorEinde : Nat) (o : Gebreksontbinding) (onverwijldGemeld : Bool := true) : Nat :=
  if g.schade.any (·.aansprakelijk) then doorGebrek + g.eindeschade o doorEinde else art7_222_vergoeding onverwijldGemeld (doorGebrek + g.eindeschade o doorEinde)

/-- **Brandt het huis buiten ieders schuld af, dan kan ook de verhuurder van de huur af, zonder verhuiskosten te betalen.** Is de brand aan hem te wijten, dan betaalt hij die wel. Zolang hij het gebrek moet verhelpen, mag hij dit artikel niet gebruiken. -/
theorem art7_210_brand (s e : Nat) (g : Huurgebrek) (hv : g.verhelpen = true) : let weg : Huurgebrek := { onmogelijk := true }
    weg.beidenOntbinden true = true ∧ weg.beidenOntbinden false = false ∧ weg.schadebedrag (.later false) s e (.art210 true) = 0 ∧ weg.schadebedrag (.later true) s e (.art210 true) = s + e ∧ weg.schadebedrag (.later true) s e .geen = s ∧ g.beidenOntbinden true = false := by
  refine ⟨by decide, by decide, rfl, rfl, rfl, ?_⟩
  simp [Huurgebrek.beidenOntbinden, hv]

/-- **Brandt de huurder het huis af, dan kan de verhuurder van de huur af, en betaalt de huurder ook de huur die de verhuurder daardoor misloopt.** De verhuurder betaalt dan niets. Weet niemand hoe de brand ontstond, dan betaalt de huurder ook niets, tenzij hij het gevaar kende en zweeg. Schade die het genot niet mindert, is geen gebrek. Ligt het gebrek niet aan hem, is er geen schade aan de zaak waarvoor hij instaat en meldde hij het meteen, dan betaalt hij evenmin. -/
theorem art7_210_lid2_huurder (s e : Nat) (m : Bool) (h : Gebrekherkomst) : let brand : Huurgebrek := { onmogelijk := true, aanHuurderToeTeRekenen := true, schade := some { brand := true, toedracht := some (.huurder, true) } }
    let raadsel : Huurgebrek := { onmogelijk := true, schade := some { brand := true } }
    brand.beidenOntbinden true = true ∧ brand.schadebedragHuurder s e (.art210 true) m = s + e ∧ brand.schadebedrag h s e (.art210 true) = 0 ∧ raadsel.beidenOntbinden true = true ∧
    raadsel.schadebedragHuurder s e (.art210 true) = 0 ∧ raadsel.schadebedragHuurder s e (.art210 true) false = s + e ∧ ({ onmogelijk := true, aanHuurderToeTeRekenen := true } : Huurgebrek).beidenOntbinden true = false ∧ { brand with minderGenot := false }.beidenOntbinden true = false ∧
    ({ onmogelijk := true } : Huurgebrek).schadebedragHuurder s e (.art210 true) = 0 := by
  refine ⟨by decide, rfl, ?_, by decide, rfl, rfl, by decide, by decide, rfl⟩
  simp [Huurgebrek.schadebedrag, Huurgebrek.schadevergoeding, Huurgebrek.isGebrek]

/-- **De schade door het einde van de huur telt alleen mee als de huur door het gebrek zelf eindigde**: volgens art. 7:210, en dus alleen als er van het genot niets over was, of volgens art. 7:279. Ontbindt iemand om een andere reden, dan geldt art. 6:277. -/
theorem art7_210_lid2_anderEinde (s e : Nat) : let weg : Huurgebrek := { onmogelijk := true }
    weg.schadebedrag (.later true) s e (.art210 false) = s ∧ weg.schadebedrag (.later true) s e .anders = s ∧ weg.schadebedrag (.later true) s e .art279 = s + e ∧ ({} : Huurgebrek).schadebedrag (.later true) s e (.art210 true) = s := ⟨rfl, rfl, rfl, rfl⟩

/-- Welke plicht van de verhuurder in het geding is, als de huurder op grond van Boek 6 wil ontbinden. -/
@[artikel "7:205"]
inductive Verhuurdersplicht where
  /-- Art. 7:206 lid 1: het gebrek verhelpen. `teDuurSinds`: de dag waarop herstel te duur werd; `none`: als het te duur is, was het dat van het begin af. -/
  | herstel (teDuurSinds : Option Dag := none)
  /-- Art. 7:203: de zaak ter beschikking stellen en laten. `gebeurt`: dat is op de dag van ontbinden zo; of het te laat was, zegt `Tekortkoming.nagekomen`. -/
  | terBeschikking (gebeurt nodigVoorGebruik : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:205: de rechten bij een gebrek komen "onverminderd alle andere rechten en vorderingen", dus naast de gewone rechten uit Boek 6: ontbinding wegens tekortkoming op dag `op`. `t`: wat er met de verbintenis `plicht` gebeurde. Hoeft de verhuurder het gebrek niet te verhelpen, dan is dat geen
tekortkoming; dat hij de zaak niet meer ter beschikking kan stellen, kan het wel zijn. Werd herstel pas onmogelijk of te duur toen hij al in verzuim was, dan schoot hij al tekort en blijft het recht. Andere lezing: art. 7:206 lid 1 noemt beide als grens van de plicht, dus vanaf die dag is er geen plicht meer waarop de huurder zich kan beroepen. Ook wie de zaak te laat krijgt, houdt het (leeskeuze van `Tekortkoming.magOntbinden`, met de andere lezing daar). Zijn schadeplicht volgt dan ook uit `Tekortkoming.schadeplichtig`.
`tijdelijk`: hij kan de zaak een tijd niet ter beschikking stellen, zoals bij een overstroming; dan is geen verzuim nodig (art. 6:265 lid 2). Bij herstel telt dat niet: zolang herstel onmogelijk is, hoeft hij niet te herstellen (art. 7:206 lid 1).
Is herstel volgens `g` of volgens `t` onmogelijk, dan geldt het als onmogelijk; de dag staat in `t.onmogelijk`, en zonder dag was het dat van het begin af. Wat er na het herstel gebeurt, telt niet. -/
@[artikel "7:203", artikel "7:205"]
def art7_205_ontbinden (g : Huurgebrek) (plicht : Verhuurdersplicht) (t : Tekortkoming) (op : Dag) (gerechtvaardigd : Bool) (tijdelijk : Option TijdelijkeOnmogelijkheid := none) : Bool :=
  match plicht with
    | .herstel teDuurSinds => { g with onmogelijk := false, teDuur := false }.verhelpen && (!(g.onmogelijk || t.zonderLevering.isOnmogelijk op) || t.onmogelijk.any (t.verzuimLoopt ·.sinds)) && (!g.teDuur || teDuurSinds.any t.verzuimLoopt) && t.magOntbinden op gerechtvaardigd
    | .terBeschikking gebeurt nodig => art7_203_tekort (gebeurt && !t.nagekomen.any (t.opeisbaar < ·)) nodig && t.magOntbinden op gerechtvaardigd tijdelijk

/-- **Brandt het huis af door schuld van de verhuurder, dan kan de huurder ook gewoon ontbinden wegens tekortkoming en schade vragen** (art. 6:74 en 6:265), zonder aanmaning: herstellen hoeft niet meer, maar een huis leveren kan de verhuurder ook niet meer. -/
theorem art7_205_afgebrand : let weg : Huurgebrek := { onmogelijk := true }; let t : Tekortkoming := { opeisbaar := 90, onmogelijk := some { sinds := 100, oorzaak := { schuld := true } } }
    art7_205_ontbinden weg (.terBeschikking false true) t 100 true = true ∧ t.schadeplichtig 100 = true ∧ art7_205_ontbinden weg .herstel t 100 true = false ∧ art7_205_ontbinden weg (.terBeschikking false false) t 100 true = false ∧
    art7_205_ontbinden weg (.terBeschikking true true) t 100 true = false ∧ art7_205_ontbinden weg (.terBeschikking false true) t 100 false = false := by decide

/-- **Kreeg de huurder de sleutels op 20 maart in plaats van 1 maart, dan kan hij op 25 maart nog ontbinden**, als de vertraging daarvoor zwaar genoeg is (`gerechtvaardigd`). Kwamen zij op tijd, of is het te late deel niet nodig voor het gebruik, dan niet. -/
theorem art7_205_teLaat : let maart (n : Nat) := Datum.nr ⟨2026, 3, n⟩; let t : Tekortkoming := { opeisbaar := maart 1, nagekomen := some (maart 20), oorzaak := { schuld := true }, gronden := [.termijn (maart 1)] }
    art7_205_ontbinden {} (.terBeschikking true true) t (maart 25) true = true ∧ art7_205_ontbinden {} (.terBeschikking true true) t (maart 25) false = false ∧ art7_205_ontbinden {} (.terBeschikking true false) t (maart 25) true = false ∧
    art7_205_ontbinden {} (.terBeschikking true true) { t with nagekomen := some (maart 1) } (maart 25) true = false := by decide +kernel

/-- **Staat de woning drie maanden onder water, dan kan de huurder ontbinden zonder eerst aan te manen** (art. 6:265 lid 2), ook al heeft de verhuurder geen schuld, als het zwaar genoeg weegt. Zonder zo'n beletsel is er verzuim nodig. Dat de verhuurder zolang niet herstelt, is geen tekortkoming. -/
theorem art7_205_overstroming : let t : Tekortkoming := { opeisbaar := 60 }; let water : Option TijdelijkeOnmogelijkheid := some { sinds := 100 }; let weg : Verhuurdersplicht := .terBeschikking false true
    art7_205_ontbinden {} weg t 130 true water = true ∧ art7_205_ontbinden {} weg t 130 true = false ∧ art7_205_ontbinden {} weg t 130 false water = false ∧ art7_205_ontbinden {} (.terBeschikking false false) t 130 true water = false ∧ art7_205_ontbinden {} weg t 99 true water = false ∧
    art7_205_ontbinden {} .herstel t 130 true water = false := by decide

/-- **Stort het dak in terwijl de verhuurder al te laat was met het lek, dan kan de huurder nog steeds ontbinden omdat er niet is hersteld.** Stortte het in voordat hij in verzuim was, dan hoefde hij niet meer te herstellen. Hetzelfde geldt als herstel door de instorting niet onmogelijk maar te duur wordt; was het onmogelijk of te duur van het begin af, dan had hij het nooit hoeven doen. Was het lek al te laat hersteld voordat het dak instortte, dan blijft het recht ook. -/
theorem art7_205_dakIngestort : let weg : Huurgebrek := { onmogelijk := true }; let t (dag : Dag) : Tekortkoming := { opeisbaar := 100, oorzaak := { schuld := true }, gronden := [.termijn 114], onmogelijk := some { sinds := dag } }
    art7_205_ontbinden weg .herstel (t 120) 130 true = true ∧ art7_205_ontbinden weg .herstel (t 110) 130 true = false ∧ art7_205_ontbinden {} .herstel (t 120) 130 true = true ∧ art7_205_ontbinden {} .herstel (t 110) 130 true = false ∧ art7_205_ontbinden {} .herstel { t 120 with nagekomen := some 118 } 130 true = true ∧ art7_205_ontbinden weg .herstel { t 120 with onmogelijk := none } 130 true = false ∧ art7_205_ontbinden { weg with teDuur := true } .herstel (t 120) 130 true = false ∧
    (let duur : Huurgebrek := { teDuur := true }; let lek := { t 120 with onmogelijk := none }
     art7_205_ontbinden duur (.herstel (some 120)) lek 130 true = true ∧ art7_205_ontbinden duur (.herstel (some 110)) lek 130 true = false ∧ art7_205_ontbinden duur .herstel lek 130 true = false) := by decide

/-- **Een huurder met een lek hoeft niet te kiezen**: dertig dagen na de melding, als de termijn voor herstel om is, krijgt hij huurvermindering, mag hij zelf herstellen én kan hij ontbinden. Is herstel te duur, dan hoeft de verhuurder het niet te doen en is dat geen reden om te ontbinden; de lagere huur blijft, en de schadevergoeding van art. 7:208 ook als het gebrek aan hem is toe te rekenen. -/
theorem art7_205_naastElkaar : let herstel : Tekortkoming := { opeisbaar := 100, oorzaak := { schuld := true }, gronden := [.termijn 114] }
    ({} : Huurgebrek).vermindering { gemeld := some 100 } 130 3000 50 = 45000 ∧ art7_206_verhaal {} herstel 130 60000 60000 = 60000 ∧ art7_205_ontbinden {} .herstel herstel 130 true = true ∧ art7_205_ontbinden {} .herstel herstel 114 true = false ∧
    art7_205_ontbinden { teDuur := true } .herstel herstel 130 true = false ∧ ({ teDuur := true } : Huurgebrek).vermindering { gemeld := some 100 } 130 3000 50 = 45000 ∧ ({ teDuur := true } : Huurgebrek).schadebedrag (.later true) 20000 0 .geen = 20000 ∧
    ({ teDuur := true } : Huurgebrek).schadebedrag (.later false) 20000 0 .geen = 0 := by decide

/-- **Wie de loodgieter binnen moet laten, houdt al zijn rechten** (art. 7:220 lid 1, slot): is de badkamer dertig dagen half bruikbaar door dringend werk dat aan de verhuurder is te wijten, dan betaalt de huurder minder huur, krijgt hij zijn schade vergoed en kan hij ontbinden als herstel uitblijft. -/
theorem art7_220_onverminderd : let badkamer : Huurgebrek := {}; let herstel : Tekortkoming := { opeisbaar := 100, oorzaak := { schuld := true }, gronden := [.termijn 114] }
    Huurwerk.dringend.gedogen = true ∧ badkamer.vermindering { gemeld := some 100 } 130 3000 50 = 45000 ∧ badkamer.schadebedrag (.later true) 20000 0 .geen = 20000 ∧ art7_205_ontbinden badkamer .herstel herstel 130 true = true := by decide

/-! ## Een derde procedeert tegen de huurder (art. 7:211) -/

/-- Een vordering tegen de huurder of onderhuurder (art. 7:211). -/
@[artikel "7:211" 1, artikel "7:211" 3]
inductive Huurdersproces where
  /-- Een derde eist de zaak op. -/
  | uitwinning
  /-- Een derde eist een recht op de zaak. `volgensHuurToegestaan`: volgens de huur mocht de zaak daarmee belast zijn. -/
  | verleningRecht (volgensHuurToegestaan : Bool)
  /-- Lid 3: de hoofdverhuurder eist iets over het ondergehuurde. -/
  | doorHoofdverhuurder
  deriving DecidableEq, Repr

/-- Art. 7:211 lid 1 en 3: moet de (onder)verhuurder na kennisgeving in het geding komen om de huurder te verdedigen? -/
@[artikel "7:211" 1, artikel "7:211" 3]
def Huurdersproces.verhuurderVerdedigt (p : Huurdersproces) (kennisgegeven : Bool) : Bool := kennisgegeven && match p with
  | .uitwinning | .doorHoofdverhuurder => true
  | .verleningRecht toegestaan => !toegestaan

/-- Art. 7:211 lid 3 met art. 212 Rv: mag de (onder)verhuurder de zaak van de huurder overnemen? Bij uitwinning en bij een recht dat er niet op had mogen rusten; de vordering van de hoofdverhuurder telt als uitwinning. -/
@[artikel "7:211" 3]
def Huurdersproces.magOvernemen : Huurdersproces → Bool
  | .uitwinning | .doorHoofdverhuurder => true
  | .verleningRecht toegestaan => !toegestaan

/-- Art. 7:211 lid 2 en 3: de kosten die de verhuurder vergoedt. `onverwijld`: `none` zonder kennisgeving. Kwam die te laat, dan alleen de kosten van daarna. -/
@[artikel "7:211" 2, artikel "7:211" 3]
def Huurdersproces.kosten (p : Huurdersproces) (onverwijld : Option Bool) (ervoor erna : Nat) : Nat :=
  if p.verhuurderVerdedigt onverwijld.isSome then (if onverwijld == some true then ervoor + erna else erna) else 0

vereist WetboekVanBurgerlijkeRechtsvordering art "212" voor Huurdersproces.magOvernemen omdat "de waarborg mag de hoofdzaak overnemen"

/-- **Een dagvaarding in de la laten liggen, kost de huurder de kosten van die tijd.** Meldt hij niets, dan krijgt hij niets. Voor een recht dat hij bij de huur accepteerde, hoeft de verhuurder niet te komen. -/
@[verkeerdeVerwijzing in "7:211" lid 3, staat WetboekVanBurgerlijkeRechtsvordering "2.9.5", bedoeld WetboekVanBurgerlijkeRechtsvordering "212"]
theorem art7_211_dagvaarding (v n : Nat) (o : Option Bool) : Huurdersproces.uitwinning.kosten (some true) v n = v + n ∧ Huurdersproces.uitwinning.kosten (some false) v n = n ∧ Huurdersproces.uitwinning.kosten none v n = 0 ∧
    (Huurdersproces.verleningRecht true).kosten o v n = 0 ∧ (Huurdersproces.verleningRecht false).kosten (some false) v n = n ∧ Huurdersproces.doorHoofdverhuurder.kosten (some true) v n = v + n ∧
    Huurdersproces.doorHoofdverhuurder.magOvernemen = Huurdersproces.uitwinning.magOvernemen := by
  cases o <;> simp [Huurdersproces.kosten, Huurdersproces.verhuurderVerdedigt, Huurdersproces.magOvernemen]

/-- **De huur kan nooit verder dalen dan tot nul**, hoe erg het gebrek ook is. -/
theorem art7_207_hoogstens (g : Huurgebrek) (v : Gebrekverloop) (op : Dag) (h p : Nat) : g.vermindering v op h p ≤ v.dagen op * h := by
  simp only [Huurgebrek.vermindering]
  split
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 100]; exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
  · exact Nat.zero_le _

/-- De verhuurder mag het proces precies overnemen waar hij de huurder ook moet verdedigen. -/
theorem art7_211_overnemen : ∀ p : Huurdersproces, p.magOvernemen = p.verhuurderVerdedigt true ∧ Huurdersproces.uitwinning.magOvernemen = true ∧ (Huurdersproces.verleningRecht true).magOvernemen = false := by
  intro p; rcases p with _ | b | _ <;> first | decide | (cases b <;> decide)

end Wetgeving.BurgerlijkWetboek
