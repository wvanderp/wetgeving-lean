import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Woonruimte
import Wetgeving.Rijk.Huisvestingswet2014.H02.Vergunning
import Wetgeving.Rijk.UitvoeringswetHuurprijzenWoonruimte.H03.Huurverhoging

/-!
# Burgerlijk Wetboek Boek 7, titel 4, afdeling 5: huurprijzen (art. 7:246–7:257)

Bron: BWBR0005290, toestand 1 januari 2027.
<https://wetten.overheid.nl/BWBR0005290/2027-01-01>

Bedragen in centen per maand, inkomens in hele euro's per jaar. Hoeveel de huur hoogstens mag stijgen (`toegelaten`) en hoeveel punten een woning heeft, bepaalt de Uitvoeringswet huurprijzen woonruimte; die staat nog grotendeels niet in Lean. Een beding in het contract en een
voorstel van de verhuurder zijn twee aparte wegen naar een hogere huur (art. 7:248 lid 1). Alle verzoeken aan de huurcommissie, ook die van art. 7:258–7:261a, staan in `Huurcommissieverzoek`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Welke regels voor welke huur (art. 7:246–7:247b) -/

/-- De soorten huur die de onderafdeling over huurprijzen onderscheidt. -/
@[artikel "7:247", artikel "7:247a", artikel "7:247b"]
inductive Huurprijsregime where
  | gereguleerd
  /-- Art. 7:247: de vrije sector. -/
  | vrij
  /-- Art. 7:247a. -/
  | ligplaats
  /-- Art. 7:247b: middeldure huur in de zin van art. 1 Huisvestingswet 2014. -/
  | middelduur
  deriving DecidableEq, Repr

/-- De feiten waaruit het regime volgt (art. 7:247 en 7:247b). -/
@[artikel "7:247", artikel "7:247a", artikel "7:247b"]
structure Huurprijsgeval where
  object : Verhuurobject := voorbeeldHuis
  /-- De huurprijs bij de aanvang van de bewoning. -/
  aanvangshuur : Nat
  /-- Het bedrag van art. 3 lid 2 van de Uitvoeringswet, vastgesteld bij maatregel. -/
  grens : Nat
  /-- De maximale huur volgens de waardering van de kwaliteit. -/
  naarKwaliteit : Nat
  /-- De huurprijs is daarna verlaagd tot onder de grens. -/
  verlaagdOnderGrens : Bool := false
  gesloten : Dag := Datum.nr ⟨2025, 1, 1⟩
  /-- De dag waarop de woning tot stand kwam. -/
  gebouwd : Dag := Datum.nr ⟨1970, 1, 1⟩
  deriving DecidableEq, Repr

/-- Art. 7:247: valt de huur in de vrije sector? Een zelfstandige woning met een aanvangshuur boven de grens, als het contract van 1 juli 1994 of later is of de woning van 1 juli 1989 of later. -/
@[artikel "7:247"]
def Huurprijsgeval.vrijeSector (h : Huurprijsgeval) : Bool :=
  h.object.zelfstandigeWoning && decide (h.grens < h.aanvangshuur) && !h.verlaagdOnderGrens && (decide (Datum.nr ⟨1994, 7, 1⟩ ≤ h.gesloten) || decide (Datum.nr ⟨1989, 7, 1⟩ ≤ h.gebouwd))

vereist UitvoeringswetHuurprijzenWoonruimte art "3" lid 2 voor Huurprijsgeval.vrijeSector omdat "het grensbedrag wordt bij algemene maatregel van bestuur vastgesteld"

/-- Art. 7:247, 7:247a en 7:247b: het regime. Leeskeuze: valt een woning onder 7:247 én 7:247b, dan gaat de vrije sector voor; dat kan bij een dure woning met weinig punten. -/
@[artikel "7:247", artikel "7:247a", artikel "7:247b"]
def Huurprijsgeval.regime (h : Huurprijsgeval) : Huurprijsregime :=
  if h.object == .ligplaats then .ligplaats
  else if h.vrijeSector then .vrij
  else if Huisvestingswet2014.art1_middeldureHuur h.object.zelfstandigeWoning h.naarKwaliteit h.aanvangshuur h.grens then .middelduur else .gereguleerd

/-- De bepalingen van onderafdeling 2 (art. 7:248–7:265). -/
@[artikel "7:247", artikel "7:247a", artikel "7:247b"]
inductive Huurprijsbepaling where
  /-- Art. 7:248 lid 1 en 2: hoe de huur omhoog mag. -/
  | verhogingswijze
  /-- Art. 7:248 lid 3 en 4: de grens aan een verhogingsbeding buiten de gereguleerde huur, en de toets door de huurcommissie. Lid 4 geldt sinds 2027 ook voor een beding volgens lid 1, zie `bedingToetsen`. -/
  | bedingBuitenRegulering
  /-- Art. 7:248 lid 5: geen verhoging zolang er vastgestelde gebreken zijn. -/
  | geenVerhogingBijGebreken
  /-- Art. 7:249: de aanvangshuur laten toetsen. -/
  | aanvangstoets
  /-- Art. 7:250 lid 1 en 2. -/
  | verhogingsritme
  /-- Art. 7:250 lid 3: verlaging op verzoek van de huurder. -/
  | verlagingHuurder
  /-- Art. 7:251: hoogstens een verhoging per twaalf maanden, en de korte verjaring. -/
  | eenmaalPerJaar
  /-- Art. 7:252 bij een voorstel tot verhoging, en bij een voorstel tot verlaging. -/
  | voorstelVerhoging | voorstelVerlaging
  /-- Art. 7:252a: verhoging naar inkomen. -/
  | inkomensverhoging
  /-- Art. 7:252b. -/
  | inkomensdaling
  /-- Art. 7:252c: ingroeihuur en inhalen. -/
  | inhaalverhoging
  /-- Art. 7:253. -/
  | bezwaar
  /-- Art. 7:254. -/
  | geweigerdeVerlaging
  /-- Art. 7:255: verbetering, met de grens van het puntenstelsel. -/
  | woningverbetering
  /-- Art. 7:255a: verbetering, zonder die grens. -/
  | woningverbeteringVrij
  /-- Art. 7:257: huurvermindering bij gebreken via de huurcommissie, en de vervaltermijn. -/
  | gebreken
  /-- Art. 7:258. -/
  | allInPrijs
  /-- Art. 7:259. -/
  | servicekosten
  /-- Art. 7:260. -/
  | servicekostengeschil
  /-- Art. 7:261 lid 1. -/
  | voorschotVerhogen
  /-- Art. 7:261 lid 2. -/
  | gezamenlijkeLevering
  /-- Art. 7:261 lid 3. -/
  | voorschotVerlagen
  /-- Art. 7:261a. -/
  | energieprestatie
  /-- Art. 7:261b. -/
  | waarborgsom
  /-- Art. 7:262. -/
  | naHuurcommissie
  /-- Art. 7:263. -/
  | ingangsdag
  /-- Art. 7:264. -/
  | onredelijkVoordeel
  /-- Art. 7:265. -/
  | dwingendRecht
  deriving DecidableEq, Repr

/-- Art. 7:247, 7:247a en 7:247b: geldt de bepaling voor deze soort huur? Art. 7:247 noemt voor de vrije sector nog "250 lid 4", dat sinds 2027 lid 3 is; zo is het hier gelezen. Voor de vrije sector en de ligplaats noemt de wet wat wél geldt, voor middeldure huur wat niet geldt. Art. 7:248 lid 3 en 7:255a lid 1 zeggen zelf dat zij niet voor de gereguleerde huur zijn. -/
@[artikel "7:247", artikel "7:247a", artikel "7:247b", artikel "7:255a" 1]
def Huurprijsbepaling.geldt (b : Huurprijsbepaling) : Huurprijsregime → Bool
  | .gereguleerd => b != .bedingBuitenRegulering && b != .woningverbeteringVrij
  | .vrij => [bedingBuitenRegulering, aanvangstoets, verlagingHuurder, eenmaalPerJaar, voorstelVerlaging, geweigerdeVerlaging, woningverbeteringVrij, servicekosten, servicekostengeschil, voorschotVerhogen, voorschotVerlagen, waarborgsom, naHuurcommissie, ingangsdag,
      onredelijkVoordeel].contains b
  | .ligplaats => [bedingBuitenRegulering, eenmaalPerJaar, servicekosten, voorschotVerhogen, naHuurcommissie, onredelijkVoordeel].contains b
  | .middelduur => ![verhogingswijze, voorstelVerhoging, inkomensverhoging, inkomensdaling, bezwaar, woningverbeteringVrij].contains b

/-- **Zonder beding kan de verhuurder in de vrije sector geen jaarlijkse verhoging voorstellen waar de huurder bezwaar tegen moet maken.** Die weg bestaat daar niet, en ook niet bij middeldure huur en een ligplaats. Na een woningverbetering kan de huur er wel zonder beding omhoog (art. 7:255a). Een beding heeft overal een maximum. -/
theorem art7_247_vrijeSector : Huurprijsbepaling.woningverbeteringVrij.geldt .vrij = true ∧ ∀ r : Huurprijsregime, r ≠ .gereguleerd → Huurprijsbepaling.verhogingswijze.geldt r = false ∧ Huurprijsbepaling.bezwaar.geldt r = false ∧ Huurprijsbepaling.voorstelVerhoging.geldt r = false ∧ Huurprijsbepaling.bedingBuitenRegulering.geldt r = true ∧
    Huurprijsbepaling.eenmaalPerJaar.geldt r = true ∧ Huurprijsbepaling.onredelijkVoordeel.geldt r = true := by
  refine ⟨rfl, ?_⟩; intro r h; cases r <;> first | exact absurd rfl h | decide

/-- **Ook wie duur huurt, kan de huurprijs binnen een half jaar laten toetsen, maar de huurder van een ligplaats niet**; die heeft evenmin een grens aan zijn waarborgsom. -/
theorem art7_249_ligplaats : Huurprijsbepaling.aanvangstoets.geldt .vrij = true ∧ Huurprijsbepaling.waarborgsom.geldt .vrij = true ∧ Huurprijsbepaling.aanvangstoets.geldt .ligplaats = false ∧ Huurprijsbepaling.waarborgsom.geldt .ligplaats = false ∧
    Huurprijsbepaling.servicekostengeschil.geldt .ligplaats = false ∧ Huurprijsbepaling.servicekosten.geldt .ligplaats = true := by decide

/-- **Bij lekkage kan een huurder in de vrije sector niet naar de huurcommissie, maar verliest hij zijn recht ook niet na zes maanden**: art. 7:257 geldt daar niet. Middeldure huur kent de huurcommissie wel. -/
theorem art7_257_nietVrij : Huurprijsbepaling.gebreken.geldt .vrij = false ∧ Huurprijsbepaling.gebreken.geldt .ligplaats = false ∧ Huurprijsbepaling.gebreken.geldt .middelduur = true ∧ Huurprijsbepaling.gebreken.geldt .gereguleerd = true ∧
    Huurprijsbepaling.allInPrijs.geldt .vrij = false ∧ Huurprijsbepaling.gezamenlijkeLevering.geldt .vrij = false ∧ Huurprijsbepaling.energieprestatie.geldt .vrij = false := by decide

/-- **De wet vergeet te zeggen dat de beschermende regels in de vrije sector dwingend zijn**: art. 7:265 staat niet in de lijst van art. 7:247 en 7:247a. Alleen waar de bepaling zelf "nietig" zegt, zoals art. 7:248 lid 3, 7:251 en 7:264, is dat duidelijk. -/
theorem art7_265_nietVrij : Huurprijsbepaling.dwingendRecht.geldt .vrij = false ∧ Huurprijsbepaling.dwingendRecht.geldt .ligplaats = false ∧ Huurprijsbepaling.dwingendRecht.geldt .middelduur = true ∧ Huurprijsbepaling.dwingendRecht.geldt .gereguleerd = true := by decide

/-- **Voor elke soort huur geldt precies één regel over woningverbetering, behalve bij een ligplaats: daar geen.** -/
theorem art7_255_eenVanBeide : ∀ r : Huurprijsregime, (Huurprijsbepaling.woningverbetering.geldt r && Huurprijsbepaling.woningverbeteringVrij.geldt r) = false ∧ (Huurprijsbepaling.woningverbetering.geldt r || Huurprijsbepaling.woningverbeteringVrij.geldt r) = (r != .ligplaats) := by
  intro r; cases r <;> decide

/-- **De vrije sector begint bij de eerste huurdag, niet later**: stijgt de huur daarna boven de grens, dan blijft de woning gereguleerd. Een oud contract voor een oude woning is ook met een hoge huur gereguleerd, en een kamer altijd. -/
theorem art7_247_aanvang : let h : Huurprijsgeval := { aanvangshuur := 150000, grens := 118000, naarKwaliteit := 150000 }
    h.regime = .vrij ∧ Huurprijsgeval.regime { h with aanvangshuur := 118000 } = .middelduur ∧ Huurprijsgeval.regime { h with aanvangshuur := 118001 } = .vrij ∧ Huurprijsgeval.regime { h with aanvangshuur := 80000, naarKwaliteit := 80000 } = .gereguleerd ∧
    Huurprijsgeval.regime { h with verlaagdOnderGrens := true } = .gereguleerd ∧ Huurprijsgeval.regime { h with object := voorbeeldKamer } = .gereguleerd ∧ Huurprijsgeval.regime { h with object := .ligplaats } = .ligplaats ∧ Huurprijsgeval.regime { h with object := .woonwagen } = .gereguleerd ∧
    Huurprijsgeval.regime { h with gesloten := Datum.nr ⟨1994, 6, 30⟩ } = .gereguleerd ∧ Huurprijsgeval.regime { h with gesloten := Datum.nr ⟨1994, 7, 1⟩ } = .vrij ∧
    Huurprijsgeval.regime { h with gesloten := Datum.nr ⟨1994, 6, 30⟩, gebouwd := Datum.nr ⟨1989, 7, 1⟩ } = .vrij ∧ Huurprijsgeval.regime { h with gesloten := Datum.nr ⟨1994, 6, 30⟩, gebouwd := Datum.nr ⟨1989, 6, 30⟩ } = .gereguleerd := by decide +kernel

/-! ## Een verhogingsbeding (art. 7:248 lid 1–3) -/

/-- Art. 7:248 lid 1: kan een verhoging langs de weg van een voorstel op dag `d` ingaan? Niet zolang het contract een verhogingsbeding heeft (`vervallen`: de dag waarop het zijn kracht verloor), en daarna pas twaalf maanden na de laatste toepassing van dat beding. Leeskeuze: aan art. 7:252 "wordt toepassing gegeven" op de dag
waarop de verhoging ingaat, net als aan het beding; de brief kan dus eerder weg. Andere lezing: ook het voorstel zelf moet twaalf maanden wachten. -/
@[artikel "7:248" 1]
def art7_248_verhogingMogelijk (bedingAfgesproken : Bool) (vervallen laatsteToepassing : Option Dag) (d : Dag) : Bool :=
  !bedingAfgesproken || (vervallen.any (· ≤ d) && laatsteToepassing.all fun t => decide (naMaandenVanaf t 12 ≤ d))

/-- **Je krijgt niet twee huurverhogingen in een jaar door van het beding naar een voorstel over te stappen.** Laatste indexering op 1 juli 2025, beding vervallen op 1 januari 2026: pas op 1 juli 2026 kan de voorgestelde verhoging ingaan. -/
theorem art7_248_overstappen (l d : Dag) : let j := Datum.nr ⟨2025, 7, 1⟩; let v := Datum.nr ⟨2026, 1, 1⟩
    art7_248_verhogingMogelijk true (some v) (some j) (Datum.nr ⟨2026, 7, 1⟩) = true ∧ art7_248_verhogingMogelijk true (some v) (some j) (Datum.nr ⟨2026, 6, 30⟩) = false ∧ art7_248_verhogingMogelijk true none (some l) d = false ∧
    art7_248_verhogingMogelijk false none none d = true := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, rfl⟩

/-- Art. 7:248 lid 2 en 3: de huur na toepassing van een beding. Wat boven de toegelaten verhoging uitgaat, is nietig; voor de rest blijft het beding staan. -/
@[artikel "7:248" 2, artikel "7:248" 3]
def art7_248_huurNaBeding (huur volgensBeding toegelaten : Nat) : Nat := huur + min volgensBeding toegelaten

vereist UitvoeringswetHuurprijzenWoonruimte art "10" lid 3 voor art7_248_huurNaBeding omdat "de toegelaten verhoging in de vrije sector en bij ligplaatsen"
vereist UitvoeringswetHuurprijzenWoonruimte art "10" lid 4 voor art7_248_huurNaBeding omdat "de toegelaten verhoging bij middeldure huur"
vereist UitvoeringswetHuurprijzenWoonruimte art "10a" lid 2 voor art7_248_huurNaBeding omdat "een eerder overgeslagen verhoging mag worden ingehaald"

/-- Art. 7:248 lid 5: is een verhoging nu niet mogelijk? `gebreken`: de huurcommissie stelde gebreken vast (art. 12 en 16 van de Uitvoeringswet) en huurder en verhuurder zijn het er niet over eens dat die zijn opgeheven. Het lid gaat over een verhoging "krachtens lid 1", met een beding of
met een voorstel, en over een beding bij middeldure huur. In de vrije sector en bij een ligplaats geldt het niet. Tot 2027 stond de regel in art. 7:250 lid 2 en gold zij niet voor een beding. -/
@[artikel "7:248" 5, artikel "7:247", artikel "7:247a"]
def art7_248_lid5_geblokkeerd (r : Huurprijsregime) (gebreken : Bool) : Bool := gebreken && Huurprijsbepaling.geenVerhogingBijGebreken.geldt r

vereist UitvoeringswetHuurprijzenWoonruimte art "12" voor art7_248_lid5_geblokkeerd omdat "de huurcommissie stelt de gebreken vast bij de toets van de aanvangshuur"
vereist UitvoeringswetHuurprijzenWoonruimte art "16" voor art7_248_lid5_geblokkeerd omdat "de huurcommissie stelt de gebreken vast bij huurvermindering"

/-- Art. 7:248 lid 2, 3 en 5: de huur na toepassing van een beding, als er misschien gebreken zijn. -/
@[artikel "7:248" 2, artikel "7:248" 3, artikel "7:248" 5]
def art7_248_huurNaBedingBijGebreken (r : Huurprijsregime) (gebreken : Bool) (huur volgensBeding toegelaten : Nat) : Nat := if art7_248_lid5_geblokkeerd r gebreken then huur else art7_248_huurNaBeding huur volgensBeding toegelaten

/-- **Met vastgestelde schimmel gaat de huur sinds 2027 ook niet omhoog met een indexeringsbeding**, behalve in de vrije sector en bij een ligplaats. -/
theorem art7_248_lid5_indexering (r : Huurprijsregime) (h b t : Nat) : (r ≠ .vrij → r ≠ .ligplaats → art7_248_huurNaBedingBijGebreken r true h b t = h) ∧ art7_248_huurNaBedingBijGebreken .vrij true h b t = art7_248_huurNaBeding h b t ∧
    art7_248_huurNaBedingBijGebreken .ligplaats true h b t = art7_248_huurNaBeding h b t ∧ art7_248_huurNaBedingBijGebreken r false h b t = art7_248_huurNaBeding h b t := by
  refine ⟨?_, rfl, rfl, rfl⟩; intro h1 h2; cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- Art. 7:248 lid 4: kan de huurder een verhoging volgens een beding door de huurcommissie laten toetsen? Sinds 2027 bij elk beding, "als bedoeld in het eerste respectievelijk derde lid"; tot en met 2026 alleen bij een beding volgens lid 3, dus niet in de gereguleerde huur. Stb. 2026, 311 heeft geen overgangsrecht:
het nieuwe lid geldt voor elk verzoek vanaf 1 januari 2027. -/
@[artikel "7:248" 4]
def bedingToetsen (r : Huurprijsregime) (verzocht : Dag) : Bool := r != .gereguleerd || decide (Datum.nr ⟨2027, 1, 1⟩ ≤ verzocht)

/-- **Ook wie gereguleerd huurt, kan nu een te hoge indexering aan de huurcommissie voorleggen**, vanaf 1 januari 2027 en binnen vier maanden na de verhoging. -/
theorem art7_248_lid4_gereguleerd : let nieuw := Datum.nr ⟨2027, 1, 1⟩
    bedingToetsen .gereguleerd (nieuw - 1) = false ∧ (∀ r, bedingToetsen r nieuw = true) ∧ bedingToetsen .vrij (nieuw - 1) = true := by
  refine ⟨by decide +kernel, ?_, rfl⟩; intro r; cases r <;> decide +kernel

/-- **Een beding "elk jaar 10% erbij" is niet weg, maar levert nooit meer op dan de wet toelaat.** Bij een huur van € 1.000 en 4,4% wordt het € 1.044. -/
theorem art7_248_tienProcent (h b t : Nat) : art7_248_huurNaBeding 100000 10000 4400 = 104400 ∧ art7_248_huurNaBeding 100000 3000 4400 = 103000 ∧ art7_248_huurNaBeding h b t ≤ h + t ∧ h ≤ art7_248_huurNaBeding h b t := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;> simp only [art7_248_huurNaBeding] <;> omega

/-- Art. 7:257 lid 1 en 3: telt dag `d` mee voor de huurvermindering? Vordert de huurder binnen zes maanden na zijn melding, dan alle dagen vanaf de melding; daarna alleen de laatste zes maanden. De termijn begint met de aanvang van de dag na de melding (`termijnEindeMaanden`). -/
@[artikel "7:257" 1, artikel "7:257" 3]
def art7_257_teltMee (gemeld gevorderd d : Dag) : Bool := decide (gemeld ≤ d) && (decide (gevorderd ≤ termijnEindeMaanden gemeld 6) || decide (gevorderd ≤ maandenLater d 6))

/-! ## Verzoeken aan de huurcommissie (art. 7:238, 7:248 lid 4, 7:249, 7:253–7:255a, 7:257 en 7:258–7:261a) -/

/-- Waarover de huurcommissie (art. 3a van de Uitvoeringswet) op grond van titel 4 beslist. -/
@[artikel "7:238", artikel "7:248" 4, artikel "7:249", artikel "7:253" 1, artikel "7:253" 2, artikel "7:254", artikel "7:255" 2, artikel "7:255a" 3, artikel "7:257" 2, artikel "7:258" 3, artikel "7:260" 1, artikel "7:260" 2, artikel "7:261" 3, artikel "7:261a" 1, artikel "7:261a" 2]
inductive Huurcommissieverzoek where
  /-- Art. 7:248 lid 4: een verhoging volgens een beding (`bedingToetsen`). -/
  | bedingverhoging
  /-- Art. 7:249: de aanvangshuur van het eerste contract voor deze woning. -/
  | aanvangshuur
  /-- Art. 7:253 lid 1 en 5: de verhuurder, na bezwaar of na een aangetekend voorstel. -/
  | verhogingVerhuurder
  /-- Art. 7:253 lid 2: de huurder, na de aangetekende herinnering. -/
  | verhogingHuurder
  /-- Art. 7:254: de verhuurder wees een verlaging af. -/
  | verlaging
  /-- Art. 7:255 lid 2 en 7:255a lid 3: het bedrag na een woningverbetering. -/
  | woningverbetering
  /-- Art. 7:257 lid 2: huurvermindering wegens een aangewezen gebrek. -/
  | gebrek
  /-- Art. 7:258 lid 3: een all-inprijs splitsen. -/
  | allInPrijs
  /-- Art. 7:260: servicekosten, en bij een contract van vóór 2027 ook energie met een eigen meter. -/
  | servicekosten
  /-- Art. 7:261 lid 3: een te hoog voorschot. -/
  | voorschot
  /-- Art. 7:261a: de energieprestatievergoeding. -/
  | energieprestatie
  deriving DecidableEq, Repr

namespace Huurcommissieverzoek

/-- Wie het verzoek kan doen: de huurder, de verhuurder. -/
@[artikel "7:248" 4, artikel "7:249", artikel "7:253" 1, artikel "7:253" 2, artikel "7:254", artikel "7:255" 2, artikel "7:255a" 3, artikel "7:257" 2, artikel "7:258" 3, artikel "7:260" 1, artikel "7:261" 3, artikel "7:261a" 1]
def doorHuurder : Huurcommissieverzoek → Bool
  | .verhogingVerhuurder => false
  | _ => true

@[artikel "7:253" 1, artikel "7:253" 5, artikel "7:255" 2, artikel "7:255a" 3, artikel "7:260" 1]
def doorVerhuurder : Huurcommissieverzoek → Bool
  | .verhogingVerhuurder | .woningverbetering | .servicekosten => true
  | _ => false

/-- Hoe lang het kan. `none`: de wet noemt geen termijn. -/
@[artikel "7:248" 4, artikel "7:249", artikel "7:253" 1, artikel "7:253" 2, artikel "7:253" 5, artikel "7:254", artikel "7:255" 2, artikel "7:255a" 3, artikel "7:257" 2, artikel "7:258" 3, artikel "7:260" 2, artikel "7:261a" 2]
def termijn : Huurcommissieverzoek → Option AlgemeneTermijnenwet.Termijnduur
  | .bedingverhoging | .verhogingHuurder => some (.maanden 4)
  | .aanvangshuur | .gebrek => some (.maanden 6)
  | .verhogingVerhuurder | .verlaging | .allInPrijs => some (.weken 6)
  | .woningverbetering => some (.maanden 3)
  | .servicekosten | .energieprestatie => some (.maanden 24)
  | .voorschot => none

/-- Begint de tijd voor het verzoek pas op de dag zelf? Bij "binnen … na" wel; "tot uiterlijk" (art. 7:249, 7:254, 7:258 en 7:260) laat ook een eerder verzoek toe, en art. 7:253 lid 1 zegt alleen "tot". Voor een gebrek geldt de wachttijd van art. 7:257 lid 2. -/
@[artikel "7:248" 4, artikel "7:253" 2, artikel "7:255" 2, artikel "7:255a" 3]
def pasVanafBegin : Huurcommissieverzoek → Bool
  | .bedingverhoging | .verhogingHuurder | .woningverbetering => true
  | _ => false

/-- De laatste dag voor het verzoek. De termijn begint met de aanvang van de dag ná `vanaf` (`huurtermijnNa`); na een melding van een gebrek op 28 februari loopt zij dus tot en met 31 augustus. `vanaf`: de (voorgestelde) ingangsdag, bij een verbetering de dag dat zij klaar was, bij een gebrek de melding, en bij servicekosten de laatste dag waarop het jaaroverzicht er moest zijn. -/
@[artikel "7:238", artikel "7:248" 4, artikel "7:249", artikel "7:253" 1, artikel "7:253" 2, artikel "7:254", artikel "7:255" 2, artikel "7:255a" 3, artikel "7:257" 2, artikel "7:258" 3, artikel "7:260" 2, artikel "7:261a" 2]
def uiterlijk (v : Huurcommissieverzoek) (vanaf : Dag) : Option Dag := v.termijn.map (huurtermijnNa vanaf)

/-- Is het verzoek van dag `d` op tijd, en niet te vroeg? Voor een gebrek moet de verhuurder eerst zes weken de tijd hebben gehad (art. 7:257 lid 2, slot). -/
@[artikel "7:248" 4, artikel "7:249", artikel "7:253" 2, artikel "7:255" 2, artikel "7:255a" 3, artikel "7:257" 2]
def opTijd (v : Huurcommissieverzoek) (vanaf d : Dag) : Bool := (v.uiterlijk vanaf).all (d ≤ ·) && (!v.pasVanafBegin || decide (vanaf ≤ d)) && (v != .gebrek || decide (huurtermijnEinde vanaf (.weken 6) < d))

/-- Moet de huurcommissie de verhuurder van het verzoek van de huurder in kennis stellen (art. 7:248 lid 4 en 7:253 lid 4)? Bij art. 7:253 onverwijld. -/
@[artikel "7:248" 4, artikel "7:253" 4]
def berichtAanVerhuurder (v : Huurcommissieverzoek) : Bool := v == .bedingverhoging || v == .verhogingHuurder

/-- Art. 7:257 lid 2: kan de huurder die op dag `gemeld` een gebrek meldde, op dag `d` bij de huurcommissie terecht? Alleen als hij het "schriftelijk" meldde; voor de rechter (lid 1) hoeft dat niet. Lezing: omdat Stb. 2026, 311 geen overgangsrecht heeft, geldt die eis voor elk verzoek vanaf
1 januari 2027, ook na een mondelinge melding uit 2026. Andere lezing: een melding van vóór 2027 blijft goed. -/
@[artikel "7:257" 2]
def gebrekVoorleggen (gemeld d : Dag) (schriftelijk : Bool) : Bool := gebrek.opTijd gemeld d && (schriftelijk || decide (d < Datum.nr ⟨2027, 1, 1⟩))

end Huurcommissieverzoek

/-- **Een lek melden aan de telefoon is niet meer genoeg voor de huurcommissie**, wel voor de rechter (art. 7:257 lid 1). Gemeld op 1 november 2026: op 31 december kon het nog, op 1 januari moet de melding op papier of per mail zijn gedaan. -/
theorem art7_257_telefoon (s : Bool) : let m := Datum.nr ⟨2026, 11, 1⟩; let n := Datum.nr ⟨2027, 1, 1⟩
    Huurcommissieverzoek.gebrekVoorleggen m (n - 1) false = true ∧ Huurcommissieverzoek.gebrekVoorleggen m n false = false ∧ Huurcommissieverzoek.gebrekVoorleggen m n true = true ∧ Huurcommissieverzoek.gebrekVoorleggen m (m + 10) s = false ∧ art7_257_teltMee m n m = true := by
  cases s <;> decide +kernel

vereist UitvoeringswetHuurprijzenWoonruimte art "3a" voor Huurcommissieverzoek.uiterlijk omdat "art. 7:238: dit is de huurcommissie die beslist"
vereist UitvoeringswetHuurprijzenWoonruimte art "19bis" voor Huurcommissieverzoek.uiterlijk omdat "de regels waaraan de energieprestatievergoeding wordt getoetst"

/-- **Een te hoge aanvangshuur kun je maar een half jaar laten toetsen**: ingegaan op 1 maart 2026, dan tot en met 1 september. Tegen een verhoging volgens een beding heeft de huurder vier maanden, een verhuurder die nul op het rekest krijgt zes weken. -/
theorem art7_249_halfJaar : let m := Datum.nr ⟨2026, 3, 1⟩; let j := Datum.nr ⟨2026, 7, 1⟩
    Huurcommissieverzoek.aanvangshuur.opTijd m (Datum.nr ⟨2026, 9, 1⟩) = true ∧ Huurcommissieverzoek.aanvangshuur.opTijd m (Datum.nr ⟨2026, 9, 2⟩) = false ∧ Huurcommissieverzoek.bedingverhoging.uiterlijk j = some (Datum.nr ⟨2026, 11, 1⟩) ∧
    Huurcommissieverzoek.verhogingVerhuurder.uiterlijk j = some (Datum.nr ⟨2026, 8, 12⟩) ∧ Huurcommissieverzoek.verlaging.uiterlijk j = some (Datum.nr ⟨2026, 8, 12⟩) ∧ Huurcommissieverzoek.allInPrijs.uiterlijk j = some (Datum.nr ⟨2026, 8, 12⟩) ∧
    Huurcommissieverzoek.verhogingHuurder.uiterlijk j = some (Datum.nr ⟨2026, 11, 1⟩) ∧ Huurcommissieverzoek.woningverbetering.uiterlijk j = some (Datum.nr ⟨2026, 10, 1⟩) ∧ Huurcommissieverzoek.voorschot.uiterlijk j = none ∧
    Huurcommissieverzoek.servicekosten.uiterlijk j = some (Datum.nr ⟨2028, 7, 1⟩) ∧ Huurcommissieverzoek.energieprestatie.uiterlijk j = Huurcommissieverzoek.servicekosten.uiterlijk j := by decide +kernel

/-- **Over een badkamer die nog niet klaar is, kan de huurcommissie niets zeggen**, en over een indexering die nog moet ingaan ook niet: de termijn is "binnen" zoveel maanden "na" die dag. De aanvangshuur kan een huurder wel al vóór de ingang laten toetsen ("tot uiterlijk"). -/
theorem huurcommissie_nietTeVroeg : let k := Datum.nr ⟨2026, 7, 1⟩
    Huurcommissieverzoek.woningverbetering.opTijd k (k - 1) = false ∧ Huurcommissieverzoek.woningverbetering.opTijd k k = true ∧ Huurcommissieverzoek.woningverbetering.opTijd k (Datum.nr ⟨2026, 10, 1⟩) = true ∧ Huurcommissieverzoek.woningverbetering.opTijd k (Datum.nr ⟨2026, 10, 2⟩) = false ∧
    Huurcommissieverzoek.bedingverhoging.opTijd k (k - 1) = false ∧ Huurcommissieverzoek.bedingverhoging.opTijd k k = true ∧ Huurcommissieverzoek.verhogingHuurder.opTijd k (k - 1) = false ∧ Huurcommissieverzoek.verhogingHuurder.opTijd k k = true ∧
    Huurcommissieverzoek.aanvangshuur.opTijd k (k - 30) = true ∧ Huurcommissieverzoek.verlaging.opTijd k (k - 1) = true ∧ Huurcommissieverzoek.verhogingVerhuurder.opTijd k (k - 1) = true := by decide +kernel

/-- **Wie een lek meldt, moet de verhuurder zes weken geven, maar niet langer dan een half jaar wachten.** Gemeld op 2 maart 2026: van 14 april tot en met 2 september. -/
theorem art7_257_zesWeken : let m := Datum.nr ⟨2026, 3, 2⟩
    Huurcommissieverzoek.gebrek.opTijd m (Datum.nr ⟨2026, 4, 13⟩) = false ∧ Huurcommissieverzoek.gebrek.opTijd m (Datum.nr ⟨2026, 4, 14⟩) = true ∧ Huurcommissieverzoek.gebrek.opTijd m (Datum.nr ⟨2026, 9, 2⟩) = true ∧ Huurcommissieverzoek.gebrek.opTijd m (Datum.nr ⟨2026, 9, 3⟩) = false := by decide +kernel

/-- **Na een melding op 28 februari heeft de huurder tot en met 31 augustus**, bij de huurcommissie en bij de rechter: de zes maanden beginnen op 1 maart (art. 7:257 lid 1 en 2). -/
theorem art7_257_eindeFebruari : let f := Datum.nr ⟨2026, 2, 28⟩; let a := Datum.nr ⟨2026, 8, 31⟩
    Huurcommissieverzoek.gebrek.uiterlijk f = some a ∧ Huurcommissieverzoek.gebrek.opTijd f a = true ∧ Huurcommissieverzoek.gebrek.opTijd f (a + 1) = false ∧ art7_257_teltMee f a f = true ∧ art7_257_teltMee f (a + 1) f = false := by decide +kernel

/-- **Een kamer bij een hospita, ingegaan op 1 juli 2026: de proeftijd loopt tot en met 31 maart, de aanvangshuur kan tot en met 1 januari worden getoetst** (gekozen lezing van art. 7:232 lid 3 naast 7:249). Bij de proeftijd telt de dag van ingang mee, bij de toets niet. -/
theorem art7_249_naastHospita : let i := Datum.nr ⟨2026, 7, 1⟩; let h : Woonhuur := { object := voorbeeldKamer, ingegaan := i, bijVerhuurderInHuis := true }
    h.hospitaproeftijd (Datum.nr ⟨2027, 3, 31⟩) = true ∧ h.hospitaproeftijd (Datum.nr ⟨2027, 4, 1⟩) = false ∧ Huurcommissieverzoek.aanvangshuur.uiterlijk i = some (Datum.nr ⟨2027, 1, 1⟩) := by decide +kernel

/-- **Ook de andere termijnen in maanden tellen de hele laatste maand mee na 28 februari.** Ging de huur op 28 februari 2027 in, dan kan de aanvangshuur tot en met 31 augustus worden getoetst, en een verhoging per die dag door de huurder tot en met 30 juni. -/
theorem huurcommissie_eindeFebruari : let f := Datum.nr ⟨2027, 2, 28⟩
    Huurcommissieverzoek.aanvangshuur.uiterlijk f = some (Datum.nr ⟨2027, 8, 31⟩) ∧ Huurcommissieverzoek.verhogingHuurder.uiterlijk f = some (Datum.nr ⟨2027, 6, 30⟩) ∧ Huurcommissieverzoek.bedingverhoging.uiterlijk f = some (Datum.nr ⟨2027, 6, 30⟩) ∧
    Huurcommissieverzoek.woningverbetering.uiterlijk f = some (Datum.nr ⟨2027, 5, 31⟩) ∧ Huurcommissieverzoek.verlaging.uiterlijk f = some (Datum.nr ⟨2027, 4, 12⟩) := by decide +kernel

/-- **De verhuurder kan zelf alleen terecht over zijn eigen voorstel, een verbetering en de servicekosten.** De huurder kan overal terecht, behalve met het verzoek dat de wet aan de verhuurder geeft. Alleen bij een verhoging zegt de wet dat de commissie de verhuurder van het verzoek moet inlichten; "onverwijld" staat daarbij alleen in art. 7:253 lid 4, niet in art. 7:248 lid 4. -/
theorem huurcommissie_wieMag (v : Huurcommissieverzoek) : (v.doorHuurder || v.doorVerhuurder) = true ∧ (v.doorHuurder && v.doorVerhuurder) = (v == .woningverbetering || v == .servicekosten) ∧ (v.berichtAanVerhuurder = true → v.doorVerhuurder = false ∧ v.termijn = some (.maanden 4)) := by
  cases v <;> simp [Huurcommissieverzoek.doorHuurder, Huurcommissieverzoek.doorVerhuurder, Huurcommissieverzoek.berichtAanVerhuurder, Huurcommissieverzoek.termijn] <;> decide

/-! ## Hoe vaak (art. 7:250 en 7:251) -/

/-- Wat er eerder aan de huur is veranderd (art. 7:250 lid 1 en 2). -/
@[artikel "7:250" 1, artikel "7:250" 2]
structure Verhogingsritme where
  ingang : Dag
  /-- De laatste verhoging op deze weg. -/
  laatste : Option Dag := none
  /-- Hoeveel maanden het tijdvak vóór de laatste verhoging duurde. -/
  vorigTijdvak : Nat := 12
  deriving DecidableEq, Repr

/-- Art. 7:250 lid 1 en 2: de eerste dag waarop een volgende verhoging kan ingaan. De eerste verhoging kan al in het eerste jaar. Duurde het vorige tijdvak langer dan twaalf maanden, dan mag het volgende evenveel korter zijn;
na een tijdvak van vierentwintig maanden of meer blijft er naar de letter niets van over. Leeskeuze: "telkens tegen het einde van elkaar opvolgende tijdvakken van twaalf maanden" betekent niet eerder dan twaalf maanden na de vorige; later mag op elke dag, want lid 2 gaat zelf uit van langere tijdvakken.
Andere lezing: alleen op de jaardag. -/
@[artikel "7:250" 1, artikel "7:250" 2]
def Verhogingsritme.vroegst (r : Verhogingsritme) : Dag := r.laatste.elim r.ingang fun l => naMaandenVanaf l (12 - (r.vorigTijdvak - 12))

/-- Art. 7:250 lid 1 en 2 en 7:248 lid 5: kan een voorgestelde verhoging bij een gereguleerde huur op dag `d` ingaan? `gebreken`: zie `art7_248_lid5_geblokkeerd`. `inhaal`: het geval van art. 7:252c onder b, waarvoor het ritme niet geldt. -/
@[artikel "7:250" 1, artikel "7:250" 2, artikel "7:248" 5]
def Verhogingsritme.kan (r : Verhogingsritme) (d : Dag) (gebreken inhaal : Bool := false) : Bool := !art7_248_lid5_geblokkeerd .gereguleerd gebreken && (inhaal || decide (r.vroegst ≤ d))

/-- Art. 7:251 lid 1: is een beding nietig dat de huur binnen twaalf maanden meer dan eens verhoogt? Niet bij een woningverbetering (art. 7:255 en 7:255a) of het inhalen van art. 10a van de Uitvoeringswet. -/
@[artikel "7:251" 1]
def art7_251_nietig (verhogingenInTwaalfMaanden : Nat) (woningverbeteringOfInhaal : Bool) : Bool := decide (1 < verhogingenInTwaalfMaanden) && !woningverbeteringOfInhaal

vereist UitvoeringswetHuurprijzenWoonruimte art "10a" voor art7_251_nietig omdat "de ingroeihuur en het inhalen van een overgeslagen verhoging"

/-- **Kwam de verhoging vorig jaar twee maanden later, dan mag zij dit jaar gewoon weer op 1 juli.** Zo liggen er twee verhogingen binnen twaalf maanden; via een voorstel mag dat, met een beding is het nietig. -/
theorem art7_250_terugNaarJuli : let r : Verhogingsritme := { ingang := Datum.nr ⟨2023, 7, 1⟩, laatste := some (Datum.nr ⟨2025, 9, 1⟩), vorigTijdvak := 14 }; let juli := Datum.nr ⟨2026, 7, 1⟩
    r.kan juli = true ∧ r.kan (juli - 1) = false ∧ Verhogingsritme.kan { r with vorigTijdvak := 12 } juli = false ∧ Verhogingsritme.kan { r with vorigTijdvak := 12 } juli false true = true ∧ Verhogingsritme.kan { r with vorigTijdvak := 6 } (Datum.nr ⟨2026, 9, 1⟩) = true ∧
    Verhogingsritme.kan { r with vorigTijdvak := 6 } (Datum.nr ⟨2026, 8, 31⟩) = false ∧ art7_251_nietig 2 false = true ∧ art7_251_nietig 2 true = false ∧ art7_251_nietig 1 false = false := by decide +kernel

/-- **Wie een jaar overslaat, hoeft niet op de jaardag te wachten** (art. 7:250 lid 1 onder b, gekozen lezing). Na een tijdvak van achttien maanden duurt het volgende er nog zes, en na vierentwintig of meer geen enkele (lid 2). -/
theorem art7_250_lid2_langTijdvak : let j := Datum.nr ⟨2024, 1, 1⟩; let r : Verhogingsritme := { ingang := j }; let l := Datum.nr ⟨2026, 7, 1⟩; let na (n : Nat) : Verhogingsritme := { ingang := j, laatste := some l, vorigTijdvak := n }
    r.kan (Datum.nr ⟨2025, 5, 15⟩) = true ∧ (na 12).kan (Datum.nr ⟨2027, 10, 15⟩) = true ∧ (na 18).vroegst = Datum.nr ⟨2027, 1, 1⟩ ∧ (na 24).vroegst = l ∧ (na 30).vroegst = l ∧ (na 12).vroegst = Datum.nr ⟨2027, 7, 1⟩ := by decide +kernel

/-- **Zolang de schimmel die de huurcommissie vaststelde er nog zit, blijft de huur gelijk** (art. 7:248 lid 5), ook voor wie een verhoging wil inhalen. In het eerste jaar mag de huur al een keer omhoog. -/
theorem art7_250_schimmel (r : Verhogingsritme) (d i : Dag) (b : Bool) : r.kan d true b = false ∧ ({ ingang := i } : Verhogingsritme).kan i = true := by
  simp [Verhogingsritme.kan, Verhogingsritme.vroegst, art7_248_lid5_geblokkeerd, Huurprijsbepaling.geldt]

/-- Art. 7:251 lid 2: de termijn waarbinnen de verhuurder een huurverhoging kan opeisen: twee jaar, of een jaar als hij de huurder dat jaar niet schriftelijk over de vordering inlichtte. In afwijking van art. 3:308. -/
@[artikel "7:251" 2]
def huurverhogingsverjaring (opeisbaar : Dag) (schriftelijkGemeld : Bool) : Verjaringstermijn := { feit := opeisbaar, jaren := if schriftelijkGemeld then 2 else 1 }

/-- **Een vergeten huurverhoging verjaart na één jaar, de huur zelf pas na vijf.** -/
theorem art7_251_vergeten : let d := Datum.nr ⟨2026, 7, 1⟩
    (huurverhogingsverjaring d false).laatsteDag = Datum.nr ⟨2027, 7, 1⟩ ∧ (huurverhogingsverjaring d true).laatsteDag = Datum.nr ⟨2028, 7, 1⟩ ∧ (Vordering.periodiek d).laatsteDag = some (Datum.nr ⟨2031, 7, 1⟩) := by decide +kernel

/-! ## Het voorstel (art. 7:252 en 7:252c) -/

/-- Een voorstel om de huur te wijzigen (art. 7:252). -/
@[artikel "7:252" 1, artikel "7:252" 2, artikel "7:252" 3]
structure Huurvoorstel where
  gedaan : Dag
  ingang : Dag
  schriftelijk : Bool := true
  /-- Lid 2 onder a: de geldende huurprijs. -/
  geldendeHuur : Bool := true
  /-- Onder b: het percentage of bedrag van de wijziging. -/
  wijziging : Bool := true
  /-- Onder c: de voorgestelde huurprijs. -/
  nieuweHuur : Bool := true
  /-- Onder d: de voorgestelde ingangsdag staat erin. -/
  ingangsdag : Bool := true
  /-- Onder e: hoe en tot wanneer de huurder bezwaar maakt, en wat er gebeurt als hij zwijgt. -/
  bezwaaruitleg : Bool := true
  verlaging : Bool := false
  /-- Lid 3: bij een verlaging de waardering van de kwaliteit van de woning. -/
  puntentelling : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:252 lid 1: schriftelijk en ten minste twee maanden van tevoren. -/
@[artikel "7:252" 1]
def Huurvoorstel.opTijd (v : Huurvoorstel) : Bool := v.schriftelijk && decide (maandenLater v.gedaan 2 ≤ v.ingang)

/-- Art. 7:252 lid 1–3: voldoet het voorstel aan alle eisen? -/
@[artikel "7:252" 1, artikel "7:252" 2, artikel "7:252" 3]
def Huurvoorstel.volledig (v : Huurvoorstel) : Bool := v.opTijd && v.geldendeHuur && v.wijziging && v.nieuweHuur && v.ingangsdag && v.bezwaaruitleg && (!v.verlaging || v.puntentelling)

/-- Art. 7:252 lid 4: heeft het voorstel een gebrek waardoor de oude huur blijft gelden? Dat onder a of c iets ontbreekt, staat daar niet bij. -/
@[artikel "7:252" 4]
def Huurvoorstel.gebrekkig (v : Huurvoorstel) : Bool := !v.opTijd || !v.wijziging || !v.ingangsdag || !v.bezwaaruitleg || (v.verlaging && !v.puntentelling)

/-- Art. 7:252 lid 4: de huur na instemming met het voorstel. `nietBenadeeld`: blijkt dat de ander geen nadeel van het gebrek had, dan geldt de nieuwe huur toch. -/
@[artikel "7:252" 4]
def Huurvoorstel.huurNaInstemming (v : Huurvoorstel) (oud nieuw : Nat) (nietBenadeeld : Bool) : Nat := if v.gebrekkig && !nietBenadeeld then oud else nieuw

vereist UitvoeringswetHuurprijzenWoonruimte art "10" lid 1 voor Huurvoorstel.volledig omdat "een voorstel tot verlaging moet de waardering van de kwaliteit bevatten"

/-- **Een brief van 2 mei voor een verhoging per 1 juli is een dag te laat: de oude huur blijft gelden, ook als de huurder heeft getekend.** Tenzij blijkt dat hij er geen nadeel van had. -/
theorem art7_252_dagTeLaat (o n : Nat) : let v : Huurvoorstel := { gedaan := Datum.nr ⟨2026, 5, 2⟩, ingang := Datum.nr ⟨2026, 7, 1⟩ }
    v.huurNaInstemming o n false = o ∧ v.huurNaInstemming o n true = n ∧ Huurvoorstel.huurNaInstemming { v with gedaan := Datum.nr ⟨2026, 5, 1⟩ } o n false = n := by
  have h1 : Huurvoorstel.gebrekkig { gedaan := Datum.nr ⟨2026, 5, 2⟩, ingang := Datum.nr ⟨2026, 7, 1⟩ } = true := by decide +kernel
  have h2 : Huurvoorstel.gebrekkig { gedaan := Datum.nr ⟨2026, 5, 1⟩, ingang := Datum.nr ⟨2026, 7, 1⟩ } = false := by decide +kernel
  simp [Huurvoorstel.huurNaInstemming, h1, h2]

/-- **De brief kan al weg voordat het jaar om is** (art. 7:248 lid 1 met 7:252 lid 1). Laatste indexering op 1 juli 2025, beding vervallen op 1 januari 2026: een voorstel van 1 mei 2026 kan op 1 juli ingaan, op 30 juni niet. -/
theorem art7_248_brief : let v : Huurvoorstel := { gedaan := Datum.nr ⟨2026, 5, 1⟩, ingang := Datum.nr ⟨2026, 7, 1⟩ }; let mag := art7_248_verhogingMogelijk true (some (Datum.nr ⟨2026, 1, 1⟩)) (some (Datum.nr ⟨2025, 7, 1⟩))
    v.opTijd = true ∧ mag v.ingang = true ∧ mag (v.ingang - 1) = false ∧ mag v.gedaan = false := by decide +kernel

/-- **Ontbreekt de oude of de nieuwe huurprijs in de brief, dan is die onvolledig, maar blijft zij toch werken.** Ontbreekt het percentage, de ingangsdag, de uitleg over bezwaar of de handtekening op papier, dan niet. Een huurder die verlaging vraagt, moet punten tellen. -/
theorem art7_252_lid4_gaten (v : Huurvoorstel) (h : v.volledig = true) : v.gebrekkig = false ∧ Huurvoorstel.volledig { v with geldendeHuur := false } = false ∧ Huurvoorstel.gebrekkig { v with geldendeHuur := false } = false ∧ Huurvoorstel.volledig { v with nieuweHuur := false } = false ∧
    Huurvoorstel.gebrekkig { v with nieuweHuur := false } = false ∧ Huurvoorstel.gebrekkig { v with wijziging := false } = true ∧ Huurvoorstel.gebrekkig { v with ingangsdag := false } = true ∧ Huurvoorstel.gebrekkig { v with bezwaaruitleg := false } = true ∧
    Huurvoorstel.gebrekkig { v with schriftelijk := false } = true ∧ Huurvoorstel.gebrekkig { v with verlaging := true, puntentelling := false } = true := by
  simp only [Huurvoorstel.volledig, Huurvoorstel.opTijd, Bool.and_eq_true] at h
  simp_all [Huurvoorstel.gebrekkig, Huurvoorstel.volledig, Huurvoorstel.opTijd]
  cases hv : v.verlaging <;> simp_all

/-- Een bijzondere grond voor een voorstel tot verhoging bij een zelfstandige woning (art. 7:252c). -/
@[artikel "7:252c"]
inductive Inhaalgrond where
  /-- a: een ingroeihuur: bij de `aanvang` van de bewoning afgesproken dat de huur in `maanden` stapsgewijs naar `eindhuur` gaat. `grens`: het bedrag van art. 3 lid 2 van de Uitvoeringswet bij de aanvang; `voorgesteld`: de huur uit het voorstel. -/
  | ingroei (aanvang : Dag) (maanden eindhuur grens voorgesteld : Nat)
  /-- b: de huur is op schriftelijk verzoek van de huurder niet verhoogd of verlaagd op `overgeslagen`. `anders`: dat ging niet via art. 7:252, 7:252b of 7:257. -/
  | overgeslagen (op : Dag) (opSchriftelijkVerzoek anders : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:252c: kan de verhuurder op deze grond een verhoging per dag `ingang` voorstellen? Een stap van een ingroeihuur moet binnen de afgesproken tijd vallen en mag niet boven de afgesproken huur uitkomen. Leeskeuze: de aanvangsdag telt mee en de laatste stap kan nog ingaan op de eerste dag nadat die tijd om is (`naMaandenVanaf`), bij drie jaar vanaf 1 januari 2020 dus op 1 januari 2023. Andere lezing: "gedurende ten hoogste drie jaar" eist dat ook de laatste stap binnen die tijd valt, dus uiterlijk een dag eerder.
Bij een pauze (onder b) ligt de overgeslagen dag vóór de nieuwe verhoging, en hoogstens drie jaar ervoor. -/
@[artikel "7:252c"]
def Inhaalgrond.kan (g : Inhaalgrond) (zelfstandig : Bool) (ingang : Dag) : Bool := zelfstandig && match g with
  | .ingroei aanvang maanden eindhuur grens voorgesteld => decide (maanden ≤ 36) && decide (eindhuur ≤ grens) && decide (voorgesteld ≤ eindhuur) && decide (aanvang ≤ ingang) && decide (ingang ≤ naMaandenVanaf aanvang maanden)
  | .overgeslagen op verzoek anders => verzoek && anders && decide (op < ingang) && decide (ingang ≤ termijnEinde op 3)

/-- **Een huurpauze die je zelf vroeg, kan de verhuurder tot drie jaar later inhalen.** Overgeslagen op 1 juli 2024: tot en met 1 juli 2027. Gaf hij de pauze uit zichzelf, dan niet. -/
theorem art7_252c_pauze : let g := Inhaalgrond.overgeslagen (Datum.nr ⟨2024, 7, 1⟩); let j := Datum.nr ⟨2027, 7, 1⟩
    (g true true).kan true j = true ∧ (g true true).kan true (j + 1) = false ∧ (g false true).kan true j = false ∧ (g true false).kan true j = false ∧ (g true true).kan false j = false := by decide +kernel

/-- **Een pauze die nog moet komen, kan de verhuurder niet alvast inhalen** (art. 7:252c onder b). Overgeslagen op 1 juli 2027: een verhoging per 1 juli 2026 of per de dag van de pauze zelf kan niet op deze grond, per 2 juli 2027 wel. -/
theorem art7_252c_nietVooraf : let p := Datum.nr ⟨2027, 7, 1⟩; let g := Inhaalgrond.overgeslagen p true true
    g.kan true (Datum.nr ⟨2026, 7, 1⟩) = false ∧ g.kan true (p - 1) = false ∧ g.kan true p = false ∧ g.kan true (p + 1) = true := by decide +kernel

/-- **Ook bij een huurverhoging telt de schrikkeldag.** Een pauze per 28 februari 2025 kan nog op 29 februari 2028 worden ingehaald (art. 7:252c onder b). Een ingroeihuur van drie jaar vanaf 28 februari 2025 heeft haar laatste stap uiterlijk op 28 februari 2028, en een vanaf 29 februari 2024 op 1 maart 2027 (onder a). Werd het beding op 29 februari 2024 voor het laatst toegepast, of ging toen de laatste verhoging in, dan kan de volgende op 1 maart 2025 (art. 7:248 lid 1 en 7:250 lid 1). -/
theorem art7_252c_schrikkeldag : let s := Datum.nr ⟨2024, 2, 29⟩; let m := Datum.nr ⟨2025, 3, 1⟩; let g := Inhaalgrond.overgeslagen (Datum.nr ⟨2025, 2, 28⟩) true true; let r : Verhogingsritme := { ingang := Datum.nr ⟨2020, 1, 1⟩, laatste := some s }; let i (aanvang : Dag) := Inhaalgrond.ingroei aanvang 36 100000 100000 100000; let f := Datum.nr ⟨2025, 2, 28⟩
    g.kan true (Datum.nr ⟨2028, 2, 29⟩) = true ∧ g.kan true (Datum.nr ⟨2028, 3, 1⟩) = false ∧ (i f).kan true (Datum.nr ⟨2028, 2, 28⟩) = true ∧ (i f).kan true (Datum.nr ⟨2028, 2, 29⟩) = false ∧ (i s).kan true (Datum.nr ⟨2027, 3, 1⟩) = true ∧ (i s).kan true (Datum.nr ⟨2027, 3, 2⟩) = false ∧ art7_248_verhogingMogelijk true (some s) (some s) (m - 1) = false ∧ art7_248_verhogingMogelijk true (some s) (some s) m = true ∧
    r.vroegst = m := by decide +kernel

/-- **Een ingroeihuur loopt hoogstens drie jaar en nooit verder dan de afgesproken huur** (art. 7:252c onder a). Aanvang 1 januari 2020, in drie jaar naar € 900: de laatste stap kan op 1 januari 2023, en tien jaar later valt er niets meer in te halen. -/
theorem art7_252c_ingroei : let a := Datum.nr ⟨2020, 1, 1⟩; let g (maanden eindhuur voorgesteld : Nat) := Inhaalgrond.ingroei a maanden eindhuur 90000 voorgesteld; let drie := Datum.nr ⟨2023, 1, 1⟩
    (g 36 90000 90000).kan true drie = true ∧ (g 36 90000 90000).kan true (drie + 1) = false ∧ (g 36 90000 90000).kan true (Datum.nr ⟨2030, 1, 1⟩) = false ∧ (g 24 90000 85000).kan true drie = false ∧ (g 36 90000 90000).kan true (a - 1) = false ∧ (g 36 90000 90000).kan true a = true ∧
    (g 36 90000 90001).kan true drie = false ∧ (g 37 90000 90000).kan true drie = false ∧ (g 36 90001 90000).kan true drie = false ∧ (g 36 90000 90000).kan false drie = false := by decide +kernel

/-! ## Hogere huur bij een hoger inkomen (art. 7:252a en 7:252b) -/

/-- Een bewoner naast de huurder (art. 7:252a lid 2 onder b). -/
@[artikel "7:252a" 2]
structure Medebewoner where
  geboren : Datum
  /-- Het inkomensgegeven van art. 21 onder e van de Algemene wet inzake rijksbelastingen, in euro. -/
  inkomen : Nat
  deriving DecidableEq, Repr

/-- Art. 7:252a lid 2 onder b: wat van het inkomen van een medebewoner meetelt. Is hij op 1 januari van het jaar van de verhoging nog geen 23, dan alleen wat boven 108% van twaalf keer het minimumloon per maand uitkomt. `minimumloon`: het maandbedrag in centen van 1 januari
van het inkomenstoetsjaar. -/
@[artikel "7:252a" 2]
def Medebewoner.teltMee (m : Medebewoner) (jaarIngang minimumloon : Nat) : Nat :=
  if Datum.leeftijdBereikt m.geboren ⟨jaarIngang, 1, 1⟩ 23 then m.inkomen else m.inkomen - 12 * minimumloon * 108 / 10000

/-- Art. 7:252a lid 2 onder b: het huishoudinkomen. -/
@[artikel "7:252a" 2]
def huishoudinkomen (huurder : Nat) (anderen : List Medebewoner) (jaarIngang minimumloon : Nat) : Nat := huurder + (anderen.map (·.teltMee jaarIngang minimumloon)).sum

vereist AlgemeneWetInzakeRijksbelastingen art "21" voor Medebewoner.teltMee omdat "het inkomensgegeven uit de basisregistratie inkomen"
vereist WetMinimumloonEnMinimumvakantiebijslag art "8" lid 1 voor Medebewoner.teltMee omdat "het maandbedrag van onderdeel b"

/-- Art. 7:252a lid 2 onder d en f: het inkomenstoetsjaar, twee jaar voor het jaar van de huishoudverklaring, en het peiljaar, een jaar voor de voorgestelde ingang. -/
@[artikel "7:252a" 2]
def inkomenstoetsjaar (jaarVerklaring : Nat) : Nat := jaarVerklaring - 2

@[artikel "7:252a" 2]
def inkomenspeiljaar (jaarIngang : Nat) : Nat := jaarIngang - 1

/-- **Een bijbaan van een thuiswonende student telt niet mee, zijn eerste echte baan wel.** Bij een minimumloon van € 2.070 per maand blijft € 26.827 buiten beschouwing zolang hij op 1 januari nog geen 23 is. -/
theorem art7_252a_student : let kind (i : Nat) : Medebewoner := ⟨⟨2003, 1, 2⟩, i⟩
    huishoudinkomen 40000 [kind 20000] 2026 207000 = 40000 ∧ huishoudinkomen 40000 [kind 30000] 2026 207000 = 43173 ∧ huishoudinkomen 40000 [kind 20000] 2027 207000 = 60000 ∧ huishoudinkomen 40000 [⟨⟨2003, 1, 1⟩, 20000⟩] 2026 207000 = 60000 ∧
    inkomenstoetsjaar 2026 = 2024 ∧ inkomenspeiljaar 2026 = 2025 := by decide +kernel

/-- De soorten inkomensafhankelijke verhoging (art. 7:252a lid 1). -/
@[artikel "7:252a" 1]
inductive Inkomensverhoging where
  /-- a: een middeninkomen. -/
  | midden
  /-- b: een hoog inkomen. -/
  | hoog
  deriving DecidableEq, Repr

/-- Art. 7:252a lid 1 en 4: welke verhoging de verklaring van de inspecteur toelaat; `none`: geen. De verklaring zegt in welke groep van art. 10 lid 2 van de Uitvoeringswet het huishoudinkomen van het toetsjaar valt (`none`: onbekend). -/
@[artikel "7:252a" 1, artikel "7:252a" 4]
def Inkomensverhoging.volgensVerklaring : Option UitvoeringswetHuurprijzenWoonruimte.Inkomensgroep → Option Inkomensverhoging
  | some .midden => some .midden
  | some .hoog => some .hoog
  | some .laag | none => none

/-- Art. 7:252a lid 6: wat van het voorstel overblijft als de huurder iets aantoont. `bijzondereGroep`: hij of een huisgenoot hoort bij een groep uit de ministeriële regeling. `peil`: de inkomensgroep in het peiljaar, als hij die aantoont. Is een hoog inkomen gedaald
naar de middengroep, dan geldt het voorstel als een voorstel voor een middeninkomen; is het nog lager, dan vervalt het. -/
@[artikel "7:252a" 6]
def Inkomensverhoging.naVerweer (v : Inkomensverhoging) (bijzondereGroep : Bool) (peil : Option UitvoeringswetHuurprijzenWoonruimte.Inkomensgroep) : Option Inkomensverhoging :=
  if bijzondereGroep then none else match v, peil with
    | _, some .laag => none
    | .hoog, some .midden => some .midden
    | v, _ => some v

/-- Art. 7:252a lid 1, 3, 5 en 6: de verhoging die op deze weg tot stand komt. Zonder bijgevoegde huishoudverklaring geen, tenzij de huurder er geen nadeel van had. -/
@[artikel "7:252a" 1, artikel "7:252a" 3, artikel "7:252a" 5, artikel "7:252a" 6]
def inkomensverhoging (v : Verhuurobject) (verklaring : Option UitvoeringswetHuurprijzenWoonruimte.Inkomensgroep) (bijgevoegd nietBenadeeld bijzondereGroep : Bool) (peil : Option UitvoeringswetHuurprijzenWoonruimte.Inkomensgroep) : Option Inkomensverhoging :=
  if v.zelfstandigeWoning && (bijgevoegd || nietBenadeeld) then (Inkomensverhoging.volgensVerklaring verklaring).bind (·.naVerweer bijzondereGroep peil) else none

/-- **Ging je vorig jaar minder verdienen, dan telt dat, als je het laat zien.** Een alleenstaande verdiende in 2024 € 75.000. Verdiende hij in 2025 € 65.000, dan wordt het de verhoging voor middeninkomens, en met € 59.504 geen. Zwijgt hij, dan geldt die voor een hoog inkomen. Een stel met
hetzelfde inkomen krijgt al meteen de middelste. -/
theorem art7_252a_gedaald : let g := UitvoeringswetHuurprijzenWoonruimte.art10_lid2_groep; let v (peil : Option Nat) := inkomensverhoging voorbeeldHuis (some (g false 75000)) true false false (peil.map (g false))
    v none = some .hoog ∧ v (some 65000) = some .midden ∧ v (some 59504) = none ∧ v (some 80000) = some .hoog ∧ inkomensverhoging voorbeeldHuis (some (g true 75000)) true false false none = some .midden ∧
    inkomensverhoging voorbeeldHuis (some (g true 75000)) true false false (some (g true 68858)) = none := by decide

/-- **Geen verklaring van de Belastingdienst, geen verhoging**, en ook niet voor een kamer, bij een laag of onbekend inkomen of voor wie bij een bijzondere groep hoort. -/
theorem art7_252a_geenVerklaring (g p : Option UitvoeringswetHuurprijzenWoonruimte.Inkomensgroep) (b n : Bool) : inkomensverhoging voorbeeldHuis g false false b p = none ∧ inkomensverhoging voorbeeldKamer g b n b p = none ∧ inkomensverhoging voorbeeldHuis none true n b p = none ∧
    inkomensverhoging voorbeeldHuis (some .laag) true n b p = none ∧ inkomensverhoging voorbeeldHuis g true n true p = none ∧ inkomensverhoging voorbeeldHuis (some .hoog) false true false none = some .hoog := by
  refine ⟨rfl, ?_, rfl, rfl, ?_, rfl⟩
  · cases b <;> cases n <;> rfl
  · rcases g with _ | g
    · rfl
    · cases g <;> rfl

/-- Een voorstel van de huurder om een inkomensafhankelijke verhoging terug te draaien (art. 7:252b). -/
@[artikel "7:252b" 1, artikel "7:252b" 2, artikel "7:252b" 3]
structure Inkomensdaling where
  object : Verhuurobject := voorbeeldHuis
  /-- De huur is eerder op grond van art. 7:252a lid 1 verhoogd, op basis van dit inkomen in euro. -/
  inkomenBijVerhoging : Option Nat
  inkomenPeiljaar : Nat
  metAnderen : Bool := false
  huishouden : WetOpDeHuurtoeslag.Huishouden := .eenpersoons
  gegevensVerstrekt : Bool := true
  /-- Lid 3: blijkt dat de verhuurder geen nadeel van het verzuim had. -/
  verhuurderNietBenadeeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:252b: kan de huurder verlaging voorstellen? Het inkomen moet zijn gedaald tot hoogstens het norminkomen van art. 14 lid 1 Wet op de huurtoeslag (1°), of tot hoogstens een van de twee grenzen van art. 10 lid 2 van de Uitvoeringswet (2°). Leeskeuze: de grens die bij de verhoging hoorde. -/
@[artikel "7:252b" 1, artikel "7:252b" 2, artikel "7:252b" 3]
def Inkomensdaling.kan (i : Inkomensdaling) : Bool := i.object.zelfstandigeWoning && (i.gegevensVerstrekt || i.verhuurderNietBenadeeld) && i.inkomenBijVerhoging.any fun oud =>
  let grenzen := UitvoeringswetHuurprijzenWoonruimte.art10_lid2_grenzen i.metAnderen
  decide (i.inkomenPeiljaar < oud) && (decide (100 * i.inkomenPeiljaar ≤ i.huishouden.lid1) || decide (i.inkomenPeiljaar ≤ if oud ≤ grenzen.2 then grenzen.1 else grenzen.2))

/-- **Na ontslag of pensioen kan de huur weer omlaag, maar alleen als zij eerder om het inkomen omhoogging.** Een kleine daling binnen dezelfde groep helpt niet, en zonder bewijs van het inkomen ook niet. -/
theorem art7_252b_pensioen (p : Nat) : let i : Inkomensdaling := { inkomenBijVerhoging := some 75000, inkomenPeiljaar := 72787 }
    i.kan = true ∧ Inkomensdaling.kan { i with inkomenPeiljaar := 72788 } = false ∧ Inkomensdaling.kan { i with inkomenBijVerhoging := some 65000, inkomenPeiljaar := 61742 } = true ∧ Inkomensdaling.kan { i with inkomenBijVerhoging := some 65000, inkomenPeiljaar := 61743 } = false ∧
    Inkomensdaling.kan { i with inkomenBijVerhoging := none, inkomenPeiljaar := p } = false ∧ Inkomensdaling.kan { i with gegevensVerstrekt := false } = false ∧ Inkomensdaling.kan { i with gegevensVerstrekt := false, verhuurderNietBenadeeld := true } = true ∧
    Inkomensdaling.kan { i with object := voorbeeldKamer } = false := by
  refine ⟨by decide, by decide, by decide, by decide, by simp [Inkomensdaling.kan], by decide, by decide, by decide⟩

/-- **Onderdeel 1° voegt niets toe**: wie onder het norminkomen van de huurtoeslag zit, zit in elk geval onder de laagste grens van de Uitvoeringswet. -/
theorem art7_252b_onderdeel1 (h : WetOpDeHuurtoeslag.Huishouden) (n : Nat) (m : Bool) (hn : 100 * n ≤ h.lid1) : n ≤ (UitvoeringswetHuurprijzenWoonruimte.art10_lid2_grenzen m).1 := by
  cases h <;> cases m <;> simp only [WetOpDeHuurtoeslag.Huishouden.lid1, UitvoeringswetHuurprijzenWoonruimte.art10_lid2_grenzen, ite_true, Bool.false_eq_true, ite_false] at * <;> omega

/-! ## Verlaging op verzoek van de huurder (art. 7:250 lid 3 en 7:254) -/

/-- De huurder wil een lagere huur (art. 7:250 lid 3). -/
@[artikel "7:250" 3, artikel "7:254"]
structure Huurverlaging where
  voorstel : Huurvoorstel
  /-- Het voorstel steunt op een gedaald inkomen (art. 7:252b). -/
  daling : Option Inkomensdaling := none
  /-- De verhuurder stemde ermee in. -/
  ingestemd : Bool := false
  /-- Blijkt dat de verhuurder geen nadeel van een gebrek in het voorstel had (art. 7:252 lid 4). -/
  verhuurderNietBenadeeld : Bool := false
  /-- De dag waarop de huurder naar de huurcommissie ging, en de huur die zij redelijk vindt (art. 7:254). -/
  huurcommissie : Option (Dag × Nat) := none
  deriving DecidableEq, Repr

/-- Art. 7:250 lid 3 met 7:247 tot en met 7:247b: staat deze weg voor de huurder open? Bij een ligplaats niet, en op grond van een gedaald inkomen alleen waar art. 7:252b geldt en aan de voorwaarden daarvan is voldaan. -/
@[artikel "7:250" 3, artikel "7:252b" 1]
def Huurverlaging.mogelijk (h : Huurverlaging) (r : Huurprijsregime) : Bool :=
  Huurprijsbepaling.verlagingHuurder.geldt r && h.voorstel.verlaging && h.daling.all fun i => Huurprijsbepaling.inkomensdaling.geldt r && i.kan

/-- Art. 7:250 lid 3: de huur na het verzoek; `none`: deze weg staat niet open. Stemt de verhuurder in, dan volgens art. 7:252 lid 4. Zo niet, dan beslist de huurcommissie als de huurder op tijd naar haar toe ging (art. 7:254); anders blijft de oude huur. Zij kan de huur op dit verzoek niet verhogen. -/
@[artikel "7:250" 3, artikel "7:254"]
def Huurverlaging.huur (h : Huurverlaging) (r : Huurprijsregime) (oud nieuw : Nat) : Option Nat :=
  if h.mogelijk r then some (if h.ingestemd then h.voorstel.huurNaInstemming oud nieuw h.verhuurderNietBenadeeld
    else (h.huurcommissie.filter fun c => Huurcommissieverzoek.verlaging.opTijd h.voorstel.ingang c.1).elim oud fun c => min oud c.2) else none

/-- **Ook in de vrije sector kan de huurder om een lagere huur vragen, bij een ligplaats niet** (art. 7:250 lid 3 met 7:247 en 7:247a). Zegt de verhuurder nee op een verlaging per 1 juli 2026, dan heeft de huurder tot en met 12 augustus voor de huurcommissie. Een gedaald inkomen helpt alleen bij een gereguleerde woning
waarvan de huur eerder om het inkomen omhoogging. -/
theorem art7_250_lid3_verlaging : let h : Huurverlaging := { voorstel := { gedaan := Datum.nr ⟨2026, 5, 1⟩, ingang := Datum.nr ⟨2026, 7, 1⟩, verlaging := true, puntentelling := true } }; let naar (d : Dag) (n : Nat) : Huurverlaging := { h with huurcommissie := some (d, n) }; let laatste := Datum.nr ⟨2026, 8, 12⟩
    let ontslag : Inkomensdaling := { inkomenBijVerhoging := some 75000, inkomenPeiljaar := 50000 }
    h.huur .vrij 90000 80000 = some 90000 ∧ (naar laatste 82000).huur .vrij 90000 80000 = some 82000 ∧ (naar (laatste + 1) 82000).huur .vrij 90000 80000 = some 90000 ∧ (naar laatste 95000).huur .vrij 90000 80000 = some 90000 ∧
    ({ h with ingestemd := true } : Huurverlaging).huur .middelduur 90000 80000 = some 80000 ∧ ({ h with ingestemd := true, voorstel := { h.voorstel with puntentelling := false } } : Huurverlaging).huur .vrij 90000 80000 = some 90000 ∧
    ({ h with ingestemd := true, voorstel := { h.voorstel with puntentelling := false }, verhuurderNietBenadeeld := true } : Huurverlaging).huur .vrij 90000 80000 = some 80000 ∧
    (naar laatste 82000).huur .ligplaats 90000 80000 = none ∧ ({ h with voorstel := { h.voorstel with verlaging := false } } : Huurverlaging).mogelijk .vrij = false ∧ ({ h with daling := some ontslag } : Huurverlaging).mogelijk .gereguleerd = true ∧
    ({ h with daling := some ontslag } : Huurverlaging).mogelijk .vrij = false ∧ ({ h with daling := some { ontslag with inkomenBijVerhoging := none } } : Huurverlaging).mogelijk .gereguleerd = false := by decide +kernel

/-! ## Bezwaar tegen een verhoging (art. 7:253) -/

/-- Wat er na een voorstel tot verhoging gebeurt (art. 7:253). -/
@[artikel "7:253" 1, artikel "7:253" 2, artikel "7:253" 3, artikel "7:253" 5]
structure Verhogingsverloop where
  /-- De voorgestelde ingangsdag. -/
  ingang : Dag
  /-- De dag waarop de huurder schriftelijk verklaarde niet in te stemmen. -/
  bezwaar : Option Dag := none
  /-- Hij betaalt de verhoging en stemt daarmee in. -/
  betaalt : Bool := false
  /-- Lid 5: het voorstel zelf ging al aangetekend. -/
  voorstelAangetekend : Bool := false
  /-- De dag waarop de verhuurder aangetekend herinnerde, met een afschrift van het voorstel. -/
  herinnerd : Option Dag := none
  verzoekVerhuurder : Option Dag := none
  verzoekHuurder : Option Dag := none
  deriving DecidableEq, Repr

/-- Hoe het afloopt. -/
@[artikel "7:253" 1, artikel "7:253" 2, artikel "7:253" 3]
inductive Verhogingsuitkomst where
  /-- De huur gaat op de voorgestelde dag omhoog. -/
  | overeengekomen
  /-- De huurcommissie beslist. -/
  | huurcommissie
  | geenVerhoging
  deriving DecidableEq, Repr

/-- Art. 7:253 lid 1–3 en 5: hoe het met de verhoging afloopt als alle termijnen om zijn. De herinnering telt alleen "binnen drie maanden na" de voorgestelde ingangsdag, dus niet als zij al daarvoor kwam: tot die dag kan de huurder nog bezwaar maken. Om dezelfde reden kan de verhuurder na een aangetekend voorstel (lid 5) pas vanaf die dag naar de huurcommissie. Het verzoek van de huurder telt alleen vanaf de herinnering: lid 2 onder b stelt haar als voorwaarde en lid 3 kijkt naar wat hij "na ontvangst van" die brief doet. Leeskeuze: de dag van de herinnering geldt ook als dag van ontvangst. Andere lezing: een verzoek telt pas vanaf de dag waarop de huurder de brief echt kreeg. -/
@[artikel "7:253" 1, artikel "7:253" 2, artikel "7:253" 3, artikel "7:253" 5]
def Verhogingsverloop.uitkomst (v : Verhogingsverloop) : Verhogingsuitkomst :=
  let verhuurderOpTijd := v.verzoekVerhuurder.any (Huurcommissieverzoek.verhogingVerhuurder.opTijd v.ingang)
  if v.bezwaar.any (· < v.ingang) then (if verhuurderOpTijd then .huurcommissie else .geenVerhoging)
  else if v.betaalt then .overeengekomen
  else if v.voorstelAangetekend && verhuurderOpTijd && v.verzoekVerhuurder.any (v.ingang ≤ ·) then .huurcommissie
  else if v.herinnerd.any (fun h => decide (v.ingang ≤ h) && decide (h ≤ huurtermijnNa v.ingang (.maanden 3))) then
    (if v.verzoekHuurder.any (fun q => v.herinnerd.any (· ≤ q) && Huurcommissieverzoek.verhogingHuurder.opTijd v.ingang q) then .huurcommissie else .overeengekomen)
  else .geenVerhoging

/-- **Zwijgen en niet betalen is nog geen instemming**, maar na een aangetekende herinnering wel, als de huurder dan niet zelf naar de huurcommissie gaat. Voorstel per 1 juli 2026: herinneren kan tot en met 1 oktober, naar de commissie tot en met 1 november. -/
theorem art7_253_zwijgen : let v : Verhogingsverloop := { ingang := Datum.nr ⟨2026, 7, 1⟩ }; let herinnerd := { v with herinnerd := some (Datum.nr ⟨2026, 10, 1⟩) }
    v.uitkomst = .geenVerhoging ∧ Verhogingsverloop.uitkomst { v with betaalt := true } = .overeengekomen ∧ Verhogingsverloop.uitkomst herinnerd = .overeengekomen ∧ Verhogingsverloop.uitkomst { v with herinnerd := some (Datum.nr ⟨2026, 10, 2⟩) } = .geenVerhoging ∧
    Verhogingsverloop.uitkomst { herinnerd with verzoekHuurder := some (Datum.nr ⟨2026, 11, 1⟩) } = .huurcommissie ∧ Verhogingsverloop.uitkomst { herinnerd with verzoekHuurder := some (Datum.nr ⟨2026, 11, 2⟩) } = .overeengekomen := by decide +kernel

/-- **Een herinnering van vóór de ingangsdag maakt van zwijgen geen instemming** (art. 7:253 lid 2 onder b en lid 3). Voorstel per 1 juli 2026: een aangetekende brief van 30 juni telt niet, een van 1 juli wel. Ook het verzoek van de verhuurder na een aangetekend voorstel kan pas vanaf 1 juli. -/
theorem art7_253_teVroegHerinnerd : let i := Datum.nr ⟨2026, 7, 1⟩; let v (h : Dag) : Verhogingsverloop := { ingang := i, herinnerd := some h }; let a (d : Dag) : Verhogingsverloop := { ingang := i, voorstelAangetekend := true, verzoekVerhuurder := some d }
    (v (Datum.nr ⟨2026, 6, 10⟩)).uitkomst = .geenVerhoging ∧ (v (i - 1)).uitkomst = .geenVerhoging ∧ (v i).uitkomst = .overeengekomen ∧ (a (i - 1)).uitkomst = .geenVerhoging ∧ (a i).uitkomst = .huurcommissie := by decide +kernel

/-- **Wie al vóór de herinnering naar de huurcommissie schreef en daarna niets meer doet, zit toch aan de verhoging vast** (art. 7:253 lid 2 en 3). Voorstel per 1 juli 2026, verzoek op 5 juli, herinnering op 1 september. Een verzoek vanaf 1 september telt wel. Is er nooit herinnerd, dan is er ook geen verhoging. -/
theorem art7_253_teVroegVerzocht : let s := Datum.nr ⟨2026, 9, 1⟩; let v (q : Dag) : Verhogingsverloop := { ingang := Datum.nr ⟨2026, 7, 1⟩, herinnerd := some s, verzoekHuurder := some q }; let juli := Datum.nr ⟨2026, 7, 5⟩
    (v juli).uitkomst = .overeengekomen ∧ (v (s - 1)).uitkomst = .overeengekomen ∧ (v s).uitkomst = .huurcommissie ∧ (v (s + 1)).uitkomst = .huurcommissie ∧ Verhogingsverloop.uitkomst { v juli with herinnerd := none } = .geenVerhoging := by decide +kernel

/-- **Na een voorstel per 28 februari kan de verhuurder tot en met 31 mei herinneren** (art. 7:253 lid 2 onder b). -/
theorem art7_253_eindeFebruari : let v (h : Dag) : Verhogingsverloop := { ingang := Datum.nr ⟨2027, 2, 28⟩, herinnerd := some h }; let mei := Datum.nr ⟨2027, 5, 31⟩
    (v mei).uitkomst = .overeengekomen ∧ (v (mei + 1)).uitkomst = .geenVerhoging := by decide +kernel

/-- **Maakt de huurder op tijd bezwaar, dan moet de verhuurder in actie komen**, binnen zes weken. Doet hij niets, dan blijft de huur gelijk. Bezwaar op de ingangsdag zelf is te laat. Een aangetekend voorstel geeft de verhuurder een kortere weg zonder herinnering. -/
theorem art7_253_bezwaar : let i := Datum.nr ⟨2026, 7, 1⟩; let v : Verhogingsverloop := { ingang := i, bezwaar := some (i - 1) }
    v.uitkomst = .geenVerhoging ∧ Verhogingsverloop.uitkomst { v with verzoekVerhuurder := some (Datum.nr ⟨2026, 8, 12⟩) } = .huurcommissie ∧ Verhogingsverloop.uitkomst { v with verzoekVerhuurder := some (Datum.nr ⟨2026, 8, 13⟩) } = .geenVerhoging ∧
    Verhogingsverloop.uitkomst { v with bezwaar := some i, betaalt := true } = .overeengekomen ∧ Verhogingsverloop.uitkomst { v with bezwaar := none, voorstelAangetekend := true, verzoekVerhuurder := some (Datum.nr ⟨2026, 8, 12⟩) } = .huurcommissie ∧
    Verhogingsverloop.uitkomst { v with bezwaar := none, verzoekVerhuurder := some (Datum.nr ⟨2026, 8, 12⟩) } = .geenVerhoging ∧ Verhogingsverloop.uitkomst { v with bezwaar := none, voorstelAangetekend := true, verzoekVerhuurder := some (Datum.nr ⟨2026, 8, 13⟩) } = .geenVerhoging := by decide +kernel

/-- **Wie bij een voorstel per 1 juli 2026 pas op de laatste dag wordt herinnerd, heeft nog een maand**: van 1 oktober tot en met 1 november. De termijn van de huurder loopt vanaf de ingangsdag, niet vanaf de brief. Het kan ook korter: bij een voorstel per 1 oktober 2026 schuift de laatste dag voor de herinnering op
van nieuwjaarsdag naar maandag 4 januari, maar de vier maanden van de huurder schuiven niet mee en eindigen op 1 februari (Algemene termijnenwet, art. 1 en 4). -/
theorem art7_253_eenMaand : let i := Datum.nr ⟨2026, 7, 1⟩
    huurtermijnNa i (.maanden 3) = Datum.nr ⟨2026, 10, 1⟩ ∧ Huurcommissieverzoek.verhogingHuurder.uiterlijk i = some (maandenLater (huurtermijnNa i (.maanden 3)) 1) ∧
    huurtermijnNa (Datum.nr ⟨2026, 10, 1⟩) (.maanden 3) = Datum.nr ⟨2027, 1, 4⟩ ∧ Huurcommissieverzoek.verhogingHuurder.uiterlijk (Datum.nr ⟨2026, 10, 1⟩) = some (Datum.nr ⟨2027, 2, 1⟩) := by decide +kernel

/-- Wat iemand bij zijn stukken moet voegen (art. 7:253 lid 1, 2 en 5). -/
@[artikel "7:253" 1, artikel "7:253" 2, artikel "7:253" 5]
inductive Verhogingsstuk where
  | afschriftVoorstel | verklaringHuurder | vervolgverklaringInspecteur | herinneringsbrief | bewijsAangetekend | inkomensgegevens
  deriving DecidableEq, Repr

/-- Waarover huurder en verhuurder het bij een voorstel van art. 7:252a oneens zijn (art. 7:253 lid 1 en 2). -/
@[artikel "7:253" 1, artikel "7:253" 2]
inductive Inkomensgeschil where
  /-- Het huishoudinkomen over het inkomenstoetsjaar, waarover de inspecteur een verklaring gaf. -/
  | toetsjaar
  /-- Een lager huishoudinkomen in het peiljaar (art. 7:252a lid 6 onder b en c). -/
  | peiljaar
  /-- De omvang van het huishouden. -/
  | omvang
  /-- De huurder of een huisgenoot hoort bij een groep van art. 7:252a lid 6 onder a. -/
  | bijzondereGroep
  deriving DecidableEq, Repr

/-- Art. 7:253 lid 1, vijfde volzin: moet de huurder hierover al bij zijn bezwaar gegevens geven? Als hij zich op art. 7:252a lid 6 beroept. Over het toetsjaar niet: daarvoor vraagt de verhuurder een vervolgverklaring (tweede volzin). Welke gegevens dat zijn, zegt een ministeriële regeling (nog niet in Lean). -/
@[artikel "7:253" 1, artikel "7:252a" 6]
def Inkomensgeschil.gegevensBijBezwaar (g : Inkomensgeschil) : Bool := g != .toetsjaar

/-- Art. 7:253 lid 1, 2 en 5: de stukken bij het verzoek. `doorHuurder`: wie het doet; langs welke weg volgt uit het verloop. `geschillen`: waarover zij het bij een voorstel van art. 7:252a oneens zijn; leeg bij een gewoon voorstel. Een vervolgverklaring van de inspecteur is alleen nodig als het bezwaar over het toetsjaar gaat. -/
@[artikel "7:253" 1, artikel "7:253" 2, artikel "7:253" 5]
def Verhogingsverloop.stukken (v : Verhogingsverloop) (doorHuurder : Bool) (geschillen : List Inkomensgeschil) : List Verhogingsstuk :=
  if doorHuurder then [.afschriftVoorstel, .herinneringsbrief] ++ (if geschillen.isEmpty then [] else [.inkomensgegevens])
  else if v.bezwaar.any (· < v.ingang) then [.afschriftVoorstel, .verklaringHuurder] ++ (if geschillen.contains .toetsjaar then [.vervolgverklaringInspecteur] else [])
  else [.afschriftVoorstel, .bewijsAangetekend]

/-- **Betwist de huurder zijn inkomen in het toetsjaar, dan moet de verhuurder terug naar de Belastingdienst.** Gaat de huurder zelf naar de commissie, dan levert hij de gegevens. -/
theorem art7_253_inkomen (i b : Dag) (h : b < i) (g : List Inkomensgeschil) : let v : Verhogingsverloop := { ingang := i, bezwaar := some b }
    (v.stukken false [.toetsjaar]).contains .vervolgverklaringInspecteur = true ∧ (v.stukken false []).contains .vervolgverklaringInspecteur = false ∧ (v.stukken true [.toetsjaar]).contains .inkomensgegevens = true ∧ (v.stukken true []).contains .inkomensgegevens = false ∧
    (v.stukken true [.toetsjaar]).contains .vervolgverklaringInspecteur = false ∧ (({ v with bezwaar := none } : Verhogingsverloop).stukken false g).contains .bewijsAangetekend = true ∧ (v.stukken false g).contains .verklaringHuurder = true := by
  simp [Verhogingsverloop.stukken, h] <;> decide

/-- **Beroept de huurder zich alleen op een bijzondere groep, de omvang van zijn huishouden of een lager inkomen in het peiljaar, dan hoeft de verhuurder niet terug naar de Belastingdienst** (art. 7:253 lid 1): daarover moet de huurder zelf gegevens bij zijn bezwaar voegen. -/
theorem art7_253_geenVervolgverklaring (i b : Dag) (h : b < i) (g : Inkomensgeschil) : (({ ingang := i, bezwaar := some b } : Verhogingsverloop).stukken false [g]).contains .vervolgverklaringInspecteur = !g.gegevensBijBezwaar ∧
    (({ ingang := i, bezwaar := some b } : Verhogingsverloop).stukken true [g]).contains .inkomensgegevens = true ∧ (g.gegevensBijBezwaar = false ↔ g = .toetsjaar) := by
  cases g <;> simp [Verhogingsverloop.stukken, h, Inkomensgeschil.gegevensBijBezwaar] <;> decide

/-! ## Woningverbetering (art. 7:255 en 7:255a) -/

/-- Wat de verhuurder tijdens de huur aan de woning deed (art. 7:255 lid 1). -/
@[artikel "7:255" 1, artikel "7:255" 3, artikel "7:255a" 2]
inductive Verhuurdersingreep where
  /-- a: een aanpassing voor iemand met een handicap. `beperkingen`: aantoonbare beperkingen door ziekte of gebrek (lid 3); `tegemoetkoming`: er is op grond van een wettelijke regeling geld voor verleend. -/
  | aanpassing (beperkingen tegemoetkoming : Bool)
  /-- b: een verandering of toevoeging. `meerWoongerief`: het woongerief is gestegen. -/
  | verandering (meerWoongerief : Bool)
  /-- Het verhelpen van een gebrek (art. 7:204). -/
  | gebrekVerholpen
  deriving DecidableEq, Repr

/-- Art. 7:255 lid 1 en 3 en 7:255a lid 2: geeft de ingreep recht op een hogere huur? -/
@[artikel "7:255" 1, artikel "7:255" 3, artikel "7:255a" 2]
def Verhuurdersingreep.verhogend : Verhuurdersingreep → Bool
  | .aanpassing beperkingen tegemoetkoming => beperkingen && tegemoetkoming
  | .verandering meer => meer
  | .gebrekVerholpen => false

/-- Art. 7:255 lid 1 en 7:255a lid 2: de huur na de ingreep. `redelijk`: een bedrag in redelijke verhouding tot de kosten. `maximum`: wat volgens het puntenstelsel redelijk is; `none` in de vrije sector. Leeskeuze: het maximum kan de bestaande huur niet verlagen. -/
@[artikel "7:255" 1, artikel "7:255a" 2]
def Verhuurdersingreep.huur (v : Verhuurdersingreep) (oud redelijk : Nat) (maximum : Option Nat) : Nat := if v.verhogend then max oud (maximum.elim (oud + redelijk) (min (oud + redelijk))) else oud

vereist UitvoeringswetHuurprijzenWoonruimte art "10" lid 1 voor Verhuurdersingreep.huur omdat "de huur na de ingreep mag niet hoger zijn dan volgens de waardering redelijk is"

/-- **Een lek dak repareren mag je niet doorberekenen, een nieuwe badkamer wel.** In de gereguleerde huur stopt de verhoging bij het maximum van het puntenstelsel, in de vrije sector niet. -/
theorem art7_255_badkamer (o r : Nat) (m : Option Nat) : Verhuurdersingreep.gebrekVerholpen.huur o r m = o ∧ (Verhuurdersingreep.verandering true).huur 70000 5000 (some 72000) = 72000 ∧ (Verhuurdersingreep.verandering true).huur 70000 5000 none = 75000 ∧
    (Verhuurdersingreep.verandering true).huur 70000 5000 (some 80000) = 75000 ∧ (Verhuurdersingreep.verandering true).huur 70000 5000 (some 60000) = 70000 ∧ (Verhuurdersingreep.verandering false).huur o r m = o ∧ (Verhuurdersingreep.aanpassing true false).huur o r m = o ∧
    (Verhuurdersingreep.aanpassing false true).huur o r m = o ∧ (Verhuurdersingreep.aanpassing true true).huur 70000 5000 none = 75000 := ⟨rfl, by decide, by decide, by decide, by decide, rfl, rfl, rfl, by decide⟩

/-! ## Te laat over een gebrek (art. 7:257) -/

/-- **Wie een jaar wacht met klagen bij de rechter, krijgt nog maar een half jaar terug.** Gemeld op 1 maart 2026: vorderen op 1 september levert alles op, op 1 maart 2027 alleen vanaf 1 september. -/
theorem art7_257_halfJaar : let m := Datum.nr ⟨2026, 3, 1⟩; let sep := Datum.nr ⟨2026, 9, 1⟩; let jaar := Datum.nr ⟨2027, 3, 1⟩
    art7_257_teltMee m sep m = true ∧ art7_257_teltMee m (sep + 1) m = false ∧ art7_257_teltMee m jaar (sep - 1) = false ∧ art7_257_teltMee m jaar sep = true ∧ art7_257_teltMee m jaar (m - 1) = false ∧ art7_257_teltMee m sep (m - 1) = false := by decide +kernel

/-- Is het beding vervallen zonder ooit te zijn toegepast, dan kan een verhoging meteen ingaan, ook op de dag van het verval. -/
theorem art7_248_nooitToegepast (d : Dag) : art7_248_verhogingMogelijk true (some d) none d = true ∧ art7_248_verhogingMogelijk true (some (d + 1)) none d = false := by
  simp [art7_248_verhogingMogelijk, Nat.not_succ_le_self]

/-- Voor een te hoog voorschot is de huurder nooit te laat; de huurcommissie hoeft de verhuurder alleen bij een verhoging van het verzoek te vertellen. -/
theorem art7_261_nooitTeLaat (v d : Dag) : Huurcommissieverzoek.voorschot.opTijd v d = true ∧ Huurcommissieverzoek.bedingverhoging.berichtAanVerhuurder = true ∧ Huurcommissieverzoek.verhogingHuurder.berichtAanVerhuurder = true ∧ Huurcommissieverzoek.voorschot.berichtAanVerhuurder = false := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Wie precies de hoogste middengrens verdiende, valt terug naar de laagste grens; een gelijk inkomen is geen daling. -/
theorem art7_252b_grens : let i : Inkomensdaling := { inkomenBijVerhoging := some 72787, inkomenPeiljaar := 65000 }
    i.kan = false ∧ Inkomensdaling.kan { i with inkomenPeiljaar := 61742 } = true ∧ Inkomensdaling.kan { i with inkomenBijVerhoging := some 61742, inkomenPeiljaar := 61742 } = false := by decide

end Wetgeving.BurgerlijkWetboek
