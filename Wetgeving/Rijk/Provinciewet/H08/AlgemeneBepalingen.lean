import Wetgeving.Rijk.Bekendmakingswet.H01.Beschikbaarheid
import Wetgeving.Rijk.Gemeentewet.H08.Verhouding
import Wetgeving.Rijk.Gemeentewet.H09.Voorstel
import Wetgeving.Rijk.Provinciewet.H05.Commissies

/-!
# Provinciewet, hoofdstuk VIII: autonomie, medebewind, het Rijk en bestuursdwang (art. 105–119, 122 en 141)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

Taakverwaarlozing (art. 120–121f) staat in `H08/Indeplaatsstelling.lean`. Autonomie en medebewind zijn dezelfde begrippen als in art. 108 Gemeentewet.
-/

namespace Wetgeving.Provinciewet

open Gemeentewet (Art108_Bevoegdheid)

/-! ## Art. 105 en 106: autonomie en medebewind -/

/-- Art. 105 lid 1 en 2: aanwijzingen geven of een beslissing opleggen kan alleen in medebewind, en alleen als de bevoegdheid daartoe "bij de wet" is toegekend. -/
@[artikel "105" 1, artikel "105" 2]
def art105_lid2_aanwijzingMogelijk (b : Art108_Bevoegdheid) (bijWetToegekend : Bool) : Bool := b == .medebewind && bijWetToegekend

/-- Art. 105 lid 3: het Rijk vergoedt van medebewind wat ten laste van de provincie blijft. Een eigen regeling volgens art. 108 lid 5 of 117 lid 4 gaat voor. In euro. -/
@[artikel "105" 3]
def art105_lid3_vergoeding (b : Art108_Bevoegdheid) (kosten gedektUitAndereBron : Nat) (eigenCompensatieregeling : Option Nat) : Nat :=
  if b == .medebewind then eigenCompensatieregeling.getD (kosten - gedektUitAndereBron) else 0

/-- Voor eigen taken krijgt de provincie geen aanwijzing en geen vergoeding; voor een taak van het Rijk kan zij beide krijgen. -/
theorem art105_autonomie (w : Bool) (k g : Nat) (e : Nat) : art105_lid2_aanwijzingMogelijk .autonomie w = false ∧ art105_lid3_vergoeding .autonomie k g (some e) = 0 ∧
    art105_lid2_aanwijzingMogelijk .medebewind w = w ∧ art105_lid3_vergoeding .medebewind k g none = k - g ∧ art105_lid3_vergoeding .medebewind k g (some e) = e := by cases w <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 106: onderscheid tussen provincies kan alleen bij of krachtens de wet, en "zo nodig". -/
@[artikel "106"]
def art106_onderscheidMag (grondslag : Option Grondwet.Grondslag) (nodig : Bool) : Bool := nodig && grondslag.any (Grondwet.Wetsterm.bijOfKrachtens.toegestaan ·)

/-! ## Art. 107: medebewind doorgeven aan gemeenten en waterschappen -/

/-- Een besluit om een gevorderde bevoegdheid over te dragen aan besturen van gemeenten of waterschappen (art. 107). De Gemeentewet kent zo'n overdracht naar beneden niet. -/
@[artikel "107" 1, artikel "107" 2, artikel "107" 3]
structure OverdrachtNaarBeneden where
  bevoegdheid : Art108_Bevoegdheid
  /-- Lid 1: aard en schaal lenen zich ervoor (oordeel). -/
  aardEnSchaalGeschikt : Bool
  /-- Lid 1: elk ontvangend bestuur stemt in. -/
  bestuurStemtIn : List Bool
  /-- Lid 2: het besluit regelt de gevolgen van intrekking. -/
  intrekkingGeregeld : Bool
  /-- Lid 3: provinciale staten stemmen in met het ontwerp. -/
  statenStemmenIn : Bool
  /-- Lid 3: elke betrokken raad of elk betrokken algemeen bestuur stemt in met het ontwerp. -/
  volksvertegenwoordigingStemtIn : List Bool
  deriving DecidableEq, Repr

/-- Art. 107 lid 1–3: mag het? Alleen medebewind, en niemand krijgt een taak tegen zijn zin. -/
@[artikel "107" 1, artikel "107" 2, artikel "107" 3]
def OverdrachtNaarBeneden.toegestaan (o : OverdrachtNaarBeneden) : Bool :=
  o.bevoegdheid == .medebewind && o.aardEnSchaalGeschikt && !o.bestuurStemtIn.isEmpty && o.bestuurStemtIn.all id && o.intrekkingGeregeld && o.statenStemmenIn &&
    o.volksvertegenwoordigingStemtIn.length == o.bestuurStemtIn.length && o.volksvertegenwoordigingStemtIn.all id

/-- Elke eis telt. **Eén gemeente die weigert, houdt het hele besluit tegen**, en een eigen taak van de provincie kan zij langs deze weg niet overdragen. -/
theorem overdrachtNaarBeneden_elkeEis (a i s : Bool) : (OverdrachtNaarBeneden.mk .medebewind a [true, true] i s [true, true]).toegestaan = (a && i && s) ∧
    (OverdrachtNaarBeneden.mk .autonomie true [true] true true [true]).toegestaan = false ∧ (OverdrachtNaarBeneden.mk .medebewind true [true, false] true true [true, true]).toegestaan = false ∧
    (OverdrachtNaarBeneden.mk .medebewind true [true, true] true true [true, false]).toegestaan = false ∧ (OverdrachtNaarBeneden.mk .medebewind true [true, true] true true [true]).toegestaan = false ∧
    (OverdrachtNaarBeneden.mk .medebewind true [] true true []).toegestaan = false := by cases a <;> cases i <;> cases s <;> decide

/-- Art. 107 lid 4: de laatste dag om het besluit aan de minister wie het aangaat te zenden: een week. -/
@[artikel "107" 4]
def art107_lid4_uiterlijk (besluit : Dag) : Option Dag := AlgemeneTermijnenwet.einddag besluit (.weken 1)

/-- Een besluit van maandag 16 november 2026 gaat uiterlijk de maandag daarna naar de minister. -/
theorem art107_lid4_week : art107_lid4_uiterlijk (Datum.nr ⟨2026, 11, 16⟩) = some (Datum.nr ⟨2026, 11, 23⟩) := by decide +kernel

/-- Art. 107 lid 5, 152 lid 4 en 163 lid 2 met art. 19 Bekendmakingswet: is het overdrachtsbesluit raadpleegbaar zoals een verordening? -/
@[artikel "107" 5, artikel "152" 4, artikel "163" 2]
def overdrachtRaadpleegbaar (b : Bekendmakingswet.Beschikbaarstelling) : Bool := b.voldoet

/-- Art. 107 lid 6, 153 en 165: de voorschriften over de bevoegdheid, haar uitoefening en het toezicht gaan mee met een overgedragen bevoegdheid, die over vergaderingen niet. -/
@[artikel "107" 6, artikel "153" 1, artikel "153" 2, artikel "165" 1, artikel "165" 2]
def voorschriftGaatMee : Gemeentewet.Voorschriftsoort → Bool
  | .bevoegdheid | .uitoefening | .toezicht => true
  | .vergaderingen => false

/-- Een gemeente vergadert over een overgedragen taak dus volgens de Gemeentewet. Een overdracht die niet volledig te vinden is, voldoet niet. -/
theorem overdracht_gevolgen (g k m o : Bool) (v : Gemeentewet.Voorschriftsoort) : (voorschriftGaatMee v = false ↔ v = .vergaderingen) ∧ overdrachtRaadpleegbaar ⟨g, k, m, o, false⟩ = (g && k && m && o) := by
  refine ⟨by cases v <;> decide, by simp [overdrachtRaadpleegbaar, Bekendmakingswet.Beschikbaarstelling.voldoet]⟩

/-- Art. 107 lid 7: kan het provinciebestuur toezicht houden op de overgedragen bevoegdheid, of er voorschriften over geven? Nee. -/
@[artikel "107" 7]
def art107_lid7_provincieStuurt (overgedragenVolgensLid1 : Bool) : Bool := !overgedragenVolgensLid1

/-- Art. 107 lid 8: een afwijzing van een verzoek om overdracht heeft redenen. -/
@[artikel "107" 8]
def art107_lid8_afwijzingInOrde (metRedenen : Bool) : Bool := metRedenen

/-- **Wie overdraagt, is de zeggenschap kwijt.** Zolang de provincie de taak houdt, stuurt zij zelf; na de overdracht niet meer. Weigeren kan, met uitleg. -/
theorem art107_zeggenschap (r : Bool) : art107_lid7_provincieStuurt true = false ∧ art107_lid7_provincieStuurt false = true ∧ art107_lid8_afwijzingInOrde r = r := ⟨rfl, rfl, rfl⟩

/-! ## Art. 108 en 109: plannen en beleidsverslagen -/

/-- Art. 108 lid 1–6: mag het Rijk dit plan of verslag vragen? In een geval dat de wet bepaalt, of bij een tijdelijke specifieke uitkering, voor ten hoogste vier jaar, en nadat is aangegeven hoe de provincie wordt
gecompenseerd. De begroting en de jaarstukken vallen erbuiten. -/
@[artikel "108" 1, artikel "108" 2, artikel "108" 3, artikel "108" 4, artikel "108" 5, artikel "108" 6]
def art108_toegestaan (s : Gemeentewet.Art110_Stuk) (v : Gemeentewet.Art110_Vraag) (jaren : Nat) (wetBepaaltAndereDuur compensatieAangegeven : Bool) : Bool :=
  match s, v with
  | .begrotingOfVerantwoording, _ => true
  | _, .gevorderd bijWetBepaald => compensatieAangegeven && bijWetBepaald && (wetBepaaltAndereDuur || decide (jaren ≤ 4))
  | _, .gevraagdBijUitkering => compensatieAangegeven && decide (jaren ≤ 4)

vereist FinancieleVerhoudingswet art "17" voor art108_toegestaan omdat "de tijdelijke specifieke uitkering"

/-- Art. 109 lid 1 en 2: mag het plan worden gevorderd? Voor afstemming met het Rijk of beleid op een nieuw terrein, en zonder een van de vijf bezwaren. -/
@[artikel "109" 1, artikel "109" 2]
def art109_magVorderen (a : Gemeentewet.Art111_Afweging) : Bool :=
  !(a.beperktBeleidsruimteOntoelaatbaar || a.bestuurslastenTeHoog || a.integratieMogelijk || a.samenhangOnmogelijk || a.uitsluitendInformatie) && (a.afstemmingNodig || a.nieuwTerrein)

/-- Art. 109 lid 3 en 113 lid 2: een wetsvoorstel dat van deze regels of van de Provinciewet afwijkt, geeft de redenen in de toelichting. -/
@[artikel "109" 3, artikel "113" 2]
def afwijkingGemotiveerd (wijktAf inToelichting : Bool) : Bool := inToelichting || !wijktAf

/-! ## Art. 110–117: het Rijk en de provincie -/

/-- Art. 110 en 111: gedeputeerde staten krijgen van de minister wie het aangaat desgevraagd informatie en overleg, tenzij het openbaar belang zich verzet. -/
@[artikel "110", artikel "111"]
def informatieEnOverleg (collegeVraagt vanBelangVoorProvincie openbaarBelangVerzetZich : Bool) : Bool := collegeVraagt && vanBelangVoorProvincie && !openbaarBelangVerzetZich

/-- Een voorstel waarover gedeputeerde staten hun oordeel mogen geven (art. 112). -/
@[artikel "112" 1, artikel "112" 3]
structure Voorstel where
  /-- Lid 1: een wetsvoorstel, een ontwerp van een algemene maatregel van bestuur of van een ministeriële regeling. -/
  regelgevingVanRijk : Bool
  /-- a: er wordt regeling of bestuur gevorderd. -/
  medebewind : Bool
  /-- b: taken en bevoegdheden wijzigen in betekenende mate. -/
  wijzigtTaken : Bool
  /-- c: de financiën van de provincies zijn in betekenende mate betrokken. -/
  raaktFinancien : Bool
  /-- Lid 3: dringende omstandigheden maken vragen vooraf onmogelijk. -/
  dringend : Bool := false
  deriving DecidableEq, Repr

/-- Art. 112 lid 1 en 3: wanneer gedeputeerde staten, of een instantie die hen vertegenwoordigt (zoals het IPO), aan het woord komen: vooraf, of bij spoed zo snel mogelijk daarna. -/
@[artikel "112" 1, artikel "112" 3]
def Voorstel.moment (v : Voorstel) : Gemeentewet.Oordeelmoment :=
  if !v.regelgevingVanRijk || !(v.medebewind || v.wijzigtTaken || v.raaktFinancien) then .nietNodig else if v.dringend then .achteraf else .vooraf

/-- **Raakt een rijksregel alleen de portemonnee, dan komen de provincies volgens dit artikel vooraf aan het woord, en de gemeenten niet.** Art. 114 Gemeentewet noemt de financiën niet; of een andere wet dat overleg wel eist, is niet nagegaan. -/
theorem voorstel_financien : (Voorstel.mk true false false true false).moment = .vooraf ∧ (Voorstel.mk true false false true true).moment = .achteraf ∧ (Voorstel.mk false true true true false).moment = .nietNodig ∧
    (Voorstel.mk true true false false false).moment = .vooraf ∧ (Voorstel.mk true false true false false).moment = .vooraf ∧ (Voorstel.mk true false false false false).moment = .nietNodig ∧
    (Gemeentewet.Art114_Oordeel.mk .wet false false false).moment = .nietNodig := by decide

/-- Art. 112 lid 2: de toelichting noemt de gevolgen voor de provincies en het oordeel van gedeputeerde staten. -/
@[artikel "112" 2]
def art112_lid2_toelichtingInOrde (gevolgen oordeel : Bool) : Bool := gevolgen && oordeel

/-- Art. 113 lid 1: een medebewindswet wijkt alleen van de Provinciewet af als het openbaar belang dat bijzonder aanwijst. -/
@[artikel "113" 1]
def art113_lid1_magAfwijken (bijzonderAangewezen : Bool) : Bool := bijzonderAangewezen

/-- Art. 114 lid 1–3 en 115 lid 1: is dit een taak van de minister van BZK voor de provincies? Ook hier coördineert hij, bevordert hij beleidsvrijheid en decentralisatie, en maakt hij bedenkingen kenbaar. -/
@[artikel "114" 1, artikel "114" 2, artikel "114" 3, artikel "115" 1]
def art114_taak : Gemeentewet.Art116_Taak → Bool
  | .coordinatie | .beleidsvrijheidBevorderen | .bedenkingenKenbaarMaken | .decentralisatieBevorderen => true

/-- Art. 115 lid 2: mag een aangelegenheid rijksbeleid worden? Alleen als de provincies haar niet doelmatig en doeltreffend kunnen behartigen. -/
@[artikel "115" 2]
def art115_lid2_magNaarRijk (doelmatigDoorProvincies doeltreffendDoorProvincies : Bool) : Bool := !doelmatigDoorProvincies || !doeltreffendDoorProvincies

/-- De bestuurslaag waar een nieuwe taak hoort. -/
inductive Bestuurslaag where
  | gemeente | provincie | rijk
  deriving DecidableEq, Repr

/-- Art. 115 lid 2, "onverminderd artikel 117, tweede lid, van de Gemeentewet": eerst de gemeenten, dan de provincies, dan pas het Rijk. `gemeenten` en `provincies`: kunnen zij het doelmatig en doeltreffend? -/
@[artikel "115" 2]
def bestuurslaagVoor (gemeenten provincies : Bool) : Bestuurslaag :=
  if !Gemeentewet.art117_lid2_magCentraliseren gemeenten gemeenten then .gemeente else if !art115_lid2_magNaarRijk provincies provincies then .provincie else .rijk

/-- **Het Rijk komt als laatste aan de beurt.** Kan een gemeente het zelf, dan blijft de taak daar, ook als de provincie het ook zou kunnen. -/
theorem bestuurslaag_volgorde (p : Bool) : bestuurslaagVoor true p = .gemeente ∧ bestuurslaagVoor false true = .provincie ∧ bestuurslaagVoor false false = .rijk ∧ art115_lid2_magNaarRijk true false = true ∧
    art115_lid2_magNaarRijk false true = true := by cases p <;> decide

/-- Art. 116: wie de ministers van bericht en raad dient: gedeputeerde staten, tenzij het uitdrukkelijk van de commissaris wordt verlangd. -/
@[artikel "116"]
def art116_wie (uitdrukkelijkVanCommissaris : Bool) : Orgaan := if uitdrukkelijkVanCommissaris then .commissaris else .gedeputeerdeStaten

/-- Art. 117 lid 1 en 2: kan de plicht om systematische informatie te geven hierop berusten? Aan een minister op een wet of AMvB, aan het CBS op een AMvB. Een ministeriële regeling geeft alleen nadere voorschriften. Het
antwoord voor de provincie als vrager is hier nee: zij is zelf degene die informatie geeft. -/
@[artikel "117" 1, artikel "117" 2]
def art117_kanBerustenOp : Gemeentewet.Informatievrager → Gemeentewet.Informatiegrondslag → Bool
  | .minister, .wet | .minister, .amvb | .cbs, .amvb => true
  | _, _ => false

/-- Art. 117 lid 3–5: de regels over de verstrekking zeggen hoe de financiële gevolgen worden gecompenseerd, en de voordracht voor die AMvB komt van de minister van BZK. -/
@[artikel "117" 3, artikel "117" 4, artikel "117" 5]
def art117_regelingInOrde (compensatieGeregeld voordrachtDoorBzk : Bool) : Bool := compensatieGeregeld && voordrachtDoorBzk

/-- Het CBS kan zich niet op een wet alleen beroepen, een minister wel; en zonder regeling van de kosten geldt de plicht niet. -/
theorem art117_grondslagen (b : Bool) : ([.wet, .amvb, .provincialeVerordening, .ministerieleRegeling] : List Gemeentewet.Informatiegrondslag).map (art117_kanBerustenOp .minister) = [true, true, false, false] ∧
    ([.wet, .amvb, .provincialeVerordening, .ministerieleRegeling] : List Gemeentewet.Informatiegrondslag).map (art117_kanBerustenOp .cbs) = [false, true, false, false] ∧
    (∀ g, art117_kanBerustenOp .provincie g = false) ∧ art117_regelingInOrde false b = false ∧ art117_regelingInOrde b false = false ∧ art117_regelingInOrde true true = true := by
  refine ⟨by decide, by decide, fun g => by cases g <;> rfl, by cases b <;> rfl, by cases b <;> rfl, rfl⟩

/-! ## Art. 118 en 119: provinciale verordening en hogere regels -/

/-- Art. 118: de provincie blijft bevoegd in een onderwerp dat een wet of AMvB regelt, zolang haar verordening daar niet mee in strijd is. -/
@[artikel "118"]
def art118_verordeningToegestaan (_hogereRegelingVoorziet inStrijdMetHogereRegeling : Bool) : Bool := !inStrijdMetHogereRegeling

/-- Art. 119: een bepaling vervalt van rechtswege als een wet of AMvB in haar onderwerp voorziet. Interpretatiekeuze, zoals bij art. 122 Gemeentewet: alleen een hogere regeling die later komt. -/
@[artikel "119"]
def art119_vervallen (b : Gemeentewet.Verordeningsbepaling) : Bool := b.hogereRegelingIsLater && b.zelfdeOnderwerp

/-- Art. 118 en 119: heeft de bepaling (nog) kracht? -/
@[artikel "118", artikel "119"]
def verordeningsbepalingGeldt (b : Gemeentewet.Verordeningsbepaling) : Bool := art118_verordeningToegestaan b.zelfdeOnderwerp b.strijdig && !art119_vervallen b

/-! ## Art. 122: bestuursdwang -/

/-- Art. 122 lid 1–3: wie een last onder bestuursdwang oplegt: de commissaris voor regels die hij uitvoert, anders gedeputeerde staten. -/
@[artikel "122" 1, artikel "122" 2, artikel "122" 3]
def art122_bestuursdwangOrgaan : Orgaan → Orgaan
  | .commissaris => .commissaris
  | .gedeputeerdeStaten | .staten => .gedeputeerdeStaten

/-- Art. 122 lid 4: een bestuurscommissie met overgedragen bevoegdheden kan bestuursdwang toepassen, en tot binnentreden van een woning machtigen, alleen als ook dat uitdrukkelijk is overgedragen. -/
@[artikel "122" 4]
def art122_lid4_bestuurscommissieBevoegd (bevoegdhedenOvergedragen uitdrukkelijkOokBestuursdwang : Bool) : Bool := bevoegdhedenOvergedragen && uitdrukkelijkOokBestuursdwang

/-- Provinciale staten leggen nooit zelf een last op, en een commissie krijgt die macht niet vanzelf. -/
theorem art122_nietVanzelf (o : Orgaan) (b : Bool) : art122_bestuursdwangOrgaan o ≠ .staten ∧ art122_lid4_bestuurscommissieBevoegd true b = b ∧ art122_lid4_bestuurscommissieBevoegd false b = false := by
  cases o <;> cases b <;> decide

/-! ## Art. 141: termijnen in provinciale verordeningen -/

/-- Art. 141: op termijnen in een provinciale verordening zijn art. 1–4 Algemene termijnenwet van toepassing, tenzij de verordening anders bepaalt. -/
@[artikel "141"]
def art141_atwVanToepassing (verordeningBepaaltAnders : Bool) (duur : AlgemeneTermijnenwet.Termijnduur) (onderwerp : AlgemeneTermijnenwet.Onderwerp) : Bool :=
  !AlgemeneTermijnenwet.art4_uitgesloten duur onderwerp && !verordeningBepaaltAnders

/-- Twaalf weken schuiven op bij een feestdag, dertien weken en vierentwintig uur niet. -/
theorem art141_grenzen (d : AlgemeneTermijnenwet.Termijnduur) (o : AlgemeneTermijnenwet.Onderwerp) : art141_atwVanToepassing false (.weken 12) .overig = true ∧ art141_atwVanToepassing false (.weken 13) .overig = false ∧
    art141_atwVanToepassing false (.uren 24) .overig = false ∧ art141_atwVanToepassing true d o = false := ⟨by decide, by decide, by decide, by simp [art141_atwVanToepassing]⟩

end Wetgeving.Provinciewet
