import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Woonruimte
import Wetgeving.Rijk.Huisvestingswet2014.H02.Vergunning
import Wetgeving.Rijk.UitvoeringswetHuurprijzenWoonruimte.H03.Huurverhoging

/-!
# Burgerlijk Wetboek Boek 7, titel 4, afdeling 5: huurprijzen (art. 7:246–7:257)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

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
  /-- Art. 7:248 lid 3 en 4: de grens aan een verhogingsbeding buiten de gereguleerde huur. -/
  | bedingBuitenRegulering
  /-- Art. 7:249: de aanvangshuur laten toetsen. -/
  | aanvangstoets
  /-- Art. 7:250 lid 1–3. -/
  | verhogingsritme
  /-- Art. 7:250 lid 4: verlaging op verzoek van de huurder. -/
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

/-- Art. 7:247, 7:247a en 7:247b: geldt de bepaling voor deze soort huur? Voor de vrije sector en de ligplaats noemt de wet wat wél geldt, voor middeldure huur wat niet geldt. Art. 7:248 lid 3 en 7:255a lid 1 zeggen zelf dat zij niet voor de gereguleerde huur zijn. -/
@[artikel "7:247", artikel "7:247a", artikel "7:247b", artikel "7:255a" 1]
def Huurprijsbepaling.geldt (b : Huurprijsbepaling) : Huurprijsregime → Bool
  | .gereguleerd => b != .bedingBuitenRegulering && b != .woningverbeteringVrij
  | .vrij => [bedingBuitenRegulering, aanvangstoets, verlagingHuurder, eenmaalPerJaar, voorstelVerlaging, geweigerdeVerlaging, woningverbeteringVrij, servicekosten, servicekostengeschil, voorschotVerhogen, voorschotVerlagen, waarborgsom, naHuurcommissie, ingangsdag,
      onredelijkVoordeel].contains b
  | .ligplaats => [bedingBuitenRegulering, eenmaalPerJaar, servicekosten, voorschotVerhogen, naHuurcommissie, onredelijkVoordeel].contains b
  | .middelduur => ![verhogingswijze, voorstelVerhoging, inkomensverhoging, inkomensdaling, bezwaar, woningverbeteringVrij].contains b

/-- **Zonder beding kan de huur in de vrije sector nooit eenzijdig omhoog.** De weg van het voorstel met bezwaar bestaat daar niet, en ook niet bij middeldure huur en een ligplaats. Een beding heeft overal een maximum. -/
theorem art7_247_vrijeSector : ∀ r : Huurprijsregime, r ≠ .gereguleerd → Huurprijsbepaling.verhogingswijze.geldt r = false ∧ Huurprijsbepaling.bezwaar.geldt r = false ∧ Huurprijsbepaling.voorstelVerhoging.geldt r = false ∧ Huurprijsbepaling.bedingBuitenRegulering.geldt r = true ∧
    Huurprijsbepaling.eenmaalPerJaar.geldt r = true ∧ Huurprijsbepaling.onredelijkVoordeel.geldt r = true := by
  intro r h; cases r <;> first | exact absurd rfl h | decide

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

/-- Art. 7:248 lid 1: kan de verhuurder op dag `d` een voorstel tot verhoging doen? Niet zolang het contract een verhogingsbeding heeft (`vervallen`: de dag waarop het zijn kracht verloor), en daarna pas twaalf maanden na de laatste toepassing van dat beding. -/
@[artikel "7:248" 1]
def art7_248_voorstelMogelijk (bedingAfgesproken : Bool) (vervallen laatsteToepassing : Option Dag) (d : Dag) : Bool :=
  !bedingAfgesproken || (vervallen.any (· ≤ d) && laatsteToepassing.all fun t => decide (jarenLater t 1 ≤ d))

/-- **Je krijgt niet twee huurverhogingen in een jaar door van het beding naar een voorstel over te stappen.** Laatste indexering op 1 juli 2025, beding vervallen op 1 januari 2026: pas op 1 juli 2026 kan het voorstel ingaan. -/
theorem art7_248_overstappen (l d : Dag) : let j := Datum.nr ⟨2025, 7, 1⟩; let v := Datum.nr ⟨2026, 1, 1⟩
    art7_248_voorstelMogelijk true (some v) (some j) (Datum.nr ⟨2026, 7, 1⟩) = true ∧ art7_248_voorstelMogelijk true (some v) (some j) (Datum.nr ⟨2026, 6, 30⟩) = false ∧ art7_248_voorstelMogelijk true none (some l) d = false ∧
    art7_248_voorstelMogelijk false none none d = true := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, rfl⟩

/-- Art. 7:248 lid 2 en 3: de huur na toepassing van een beding. Wat boven de toegelaten verhoging uitgaat, is nietig; voor de rest blijft het beding staan. -/
@[artikel "7:248" 2, artikel "7:248" 3]
def art7_248_huurNaBeding (huur volgensBeding toegelaten : Nat) : Nat := huur + min volgensBeding toegelaten

vereist UitvoeringswetHuurprijzenWoonruimte art "10" lid 3 voor art7_248_huurNaBeding omdat "de toegelaten verhoging in de vrije sector en bij ligplaatsen"
vereist UitvoeringswetHuurprijzenWoonruimte art "10" lid 4 voor art7_248_huurNaBeding omdat "de toegelaten verhoging bij middeldure huur"
vereist UitvoeringswetHuurprijzenWoonruimte art "10a" lid 2 voor art7_248_huurNaBeding omdat "een eerder overgeslagen verhoging mag worden ingehaald"

/-- **Een beding "elk jaar 10% erbij" is niet weg, maar levert nooit meer op dan de wet toelaat.** Bij een huur van € 1.000 en 4,4% wordt het € 1.044. -/
theorem art7_248_tienProcent (h b t : Nat) : art7_248_huurNaBeding 100000 10000 4400 = 104400 ∧ art7_248_huurNaBeding 100000 3000 4400 = 103000 ∧ art7_248_huurNaBeding h b t ≤ h + t ∧ h ≤ art7_248_huurNaBeding h b t := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;> simp only [art7_248_huurNaBeding] <;> omega

/-! ## Verzoeken aan de huurcommissie (art. 7:238, 7:248 lid 4, 7:249, 7:253–7:255a, 7:257 en 7:258–7:261a) -/

/-- Waarover de huurcommissie (art. 3a van de Uitvoeringswet) op grond van titel 4 beslist. -/
@[artikel "7:238", artikel "7:248" 4, artikel "7:249", artikel "7:253" 1, artikel "7:253" 2, artikel "7:254", artikel "7:255" 2, artikel "7:255a" 3, artikel "7:257" 2, artikel "7:258" 3, artikel "7:260" 1, artikel "7:260" 2, artikel "7:261" 3, artikel "7:261a" 1, artikel "7:261a" 2]
inductive Huurcommissieverzoek where
  /-- Art. 7:248 lid 4: een verhoging volgens een beding buiten de gereguleerde huur. -/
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
  /-- Art. 7:260: servicekosten en energie met een eigen meter. -/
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

/-- De laatste dag voor het verzoek. `vanaf`: de (voorgestelde) ingangsdag, bij een verbetering de dag dat zij klaar was, bij een gebrek de melding, en bij servicekosten de laatste dag waarop het jaaroverzicht er moest zijn. -/
@[artikel "7:238", artikel "7:248" 4, artikel "7:249", artikel "7:253" 1, artikel "7:253" 2, artikel "7:254", artikel "7:255" 2, artikel "7:255a" 3, artikel "7:257" 2, artikel "7:258" 3, artikel "7:260" 2, artikel "7:261a" 2]
def uiterlijk (v : Huurcommissieverzoek) (vanaf : Dag) : Option Dag := v.termijn.map (huurtermijnEinde vanaf)

/-- Is het verzoek van dag `d` op tijd? Voor een gebrek moet de verhuurder eerst zes weken de tijd hebben gehad (art. 7:257 lid 2, slot). -/
@[artikel "7:249", artikel "7:257" 2]
def opTijd (v : Huurcommissieverzoek) (vanaf d : Dag) : Bool := (v.uiterlijk vanaf).all (d ≤ ·) && (v != .gebrek || decide (huurtermijnEinde vanaf (.weken 6) < d))

/-- Moet de huurcommissie de verhuurder van het verzoek van de huurder in kennis stellen (art. 7:248 lid 4 en 7:253 lid 4)? Bij art. 7:253 onverwijld. -/
@[artikel "7:248" 4, artikel "7:253" 4]
def berichtAanVerhuurder (v : Huurcommissieverzoek) : Bool := v == .bedingverhoging || v == .verhogingHuurder

end Huurcommissieverzoek

vereist UitvoeringswetHuurprijzenWoonruimte art "3a" voor Huurcommissieverzoek.uiterlijk omdat "art. 7:238: dit is de huurcommissie die beslist"
vereist UitvoeringswetHuurprijzenWoonruimte art "19bis" voor Huurcommissieverzoek.uiterlijk omdat "de regels waaraan de energieprestatievergoeding wordt getoetst"

/-- **Een te hoge aanvangshuur kun je maar een half jaar laten toetsen**: ingegaan op 1 maart 2026, dan tot en met 1 september. Tegen een verhoging volgens een beding heeft de huurder vier maanden, een verhuurder die nul op het rekest krijgt zes weken. -/
theorem art7_249_halfJaar : let m := Datum.nr ⟨2026, 3, 1⟩; let j := Datum.nr ⟨2026, 7, 1⟩
    Huurcommissieverzoek.aanvangshuur.opTijd m (Datum.nr ⟨2026, 9, 1⟩) = true ∧ Huurcommissieverzoek.aanvangshuur.opTijd m (Datum.nr ⟨2026, 9, 2⟩) = false ∧ Huurcommissieverzoek.bedingverhoging.uiterlijk j = some (Datum.nr ⟨2026, 11, 1⟩) ∧
    Huurcommissieverzoek.verhogingVerhuurder.uiterlijk j = some (Datum.nr ⟨2026, 8, 12⟩) ∧ Huurcommissieverzoek.verlaging.uiterlijk j = some (Datum.nr ⟨2026, 8, 12⟩) ∧ Huurcommissieverzoek.allInPrijs.uiterlijk j = some (Datum.nr ⟨2026, 8, 12⟩) ∧
    Huurcommissieverzoek.verhogingHuurder.uiterlijk j = some (Datum.nr ⟨2026, 11, 1⟩) ∧ Huurcommissieverzoek.woningverbetering.uiterlijk j = some (Datum.nr ⟨2026, 10, 1⟩) ∧ Huurcommissieverzoek.voorschot.uiterlijk j = none ∧
    Huurcommissieverzoek.servicekosten.uiterlijk j = some (Datum.nr ⟨2028, 7, 1⟩) ∧ Huurcommissieverzoek.energieprestatie.uiterlijk j = Huurcommissieverzoek.servicekosten.uiterlijk j := by decide +kernel

/-- **Wie een lek meldt, moet de verhuurder zes weken geven, maar niet langer dan een half jaar wachten.** Gemeld op 2 maart 2026: van 14 april tot en met 2 september. -/
theorem art7_257_zesWeken : let m := Datum.nr ⟨2026, 3, 2⟩
    Huurcommissieverzoek.gebrek.opTijd m (Datum.nr ⟨2026, 4, 13⟩) = false ∧ Huurcommissieverzoek.gebrek.opTijd m (Datum.nr ⟨2026, 4, 14⟩) = true ∧ Huurcommissieverzoek.gebrek.opTijd m (Datum.nr ⟨2026, 9, 2⟩) = true ∧ Huurcommissieverzoek.gebrek.opTijd m (Datum.nr ⟨2026, 9, 3⟩) = false := by decide +kernel

/-- **De verhuurder kan zelf alleen terecht over zijn eigen voorstel, een verbetering en de servicekosten.** De huurder kan overal terecht, behalve met het verzoek dat de wet aan de verhuurder geeft. Alleen bij een verhoging moet de commissie de verhuurder meteen inlichten. -/
theorem huurcommissie_wieMag (v : Huurcommissieverzoek) : (v.doorHuurder || v.doorVerhuurder) = true ∧ (v.doorHuurder && v.doorVerhuurder) = (v == .woningverbetering || v == .servicekosten) ∧ (v.berichtAanVerhuurder = true → v.doorVerhuurder = false ∧ v.termijn = some (.maanden 4)) := by
  cases v <;> simp [Huurcommissieverzoek.doorHuurder, Huurcommissieverzoek.doorVerhuurder, Huurcommissieverzoek.berichtAanVerhuurder, Huurcommissieverzoek.termijn] <;> decide

/-! ## Hoe vaak (art. 7:250 en 7:251) -/

/-- Wat er eerder aan de huur is veranderd (art. 7:250 lid 1 en 3). -/
@[artikel "7:250" 1, artikel "7:250" 3]
structure Verhogingsritme where
  ingang : Dag
  /-- De laatste verhoging op deze weg. -/
  laatste : Option Dag := none
  /-- Hoeveel maanden het tijdvak vóór de laatste verhoging duurde. -/
  vorigTijdvak : Nat := 12
  deriving DecidableEq, Repr

/-- Art. 7:250 lid 1 en 3: de eerste dag waarop een volgende verhoging kan ingaan. De eerste verhoging kan al in het eerste jaar. Duurde het vorige tijdvak langer dan twaalf maanden, dan mag het volgende evenveel korter zijn. -/
@[artikel "7:250" 1, artikel "7:250" 3]
def Verhogingsritme.vroegst (r : Verhogingsritme) : Dag := r.laatste.elim r.ingang fun l => maandenLater l (12 - (r.vorigTijdvak - 12))

/-- Art. 7:250 lid 1–3: kan een verhoging op dag `d` ingaan? `gebreken`: de huurcommissie stelde gebreken vast en huurder en verhuurder zijn het er niet over eens dat die zijn verholpen. `inhaal`: het geval van art. 7:252c onder b, waarvoor het ritme niet geldt. -/
@[artikel "7:250" 1, artikel "7:250" 2, artikel "7:250" 3]
def Verhogingsritme.kan (r : Verhogingsritme) (d : Dag) (gebreken inhaal : Bool := false) : Bool := !gebreken && (inhaal || decide (r.vroegst ≤ d))

vereist UitvoeringswetHuurprijzenWoonruimte art "12" voor Verhogingsritme.kan omdat "de huurcommissie stelt de gebreken vast bij de toets van de aanvangshuur"
vereist UitvoeringswetHuurprijzenWoonruimte art "16" voor Verhogingsritme.kan omdat "de huurcommissie stelt de gebreken vast bij huurvermindering"

/-- Art. 7:251 lid 1: is een beding nietig dat de huur binnen twaalf maanden meer dan eens verhoogt? Niet bij een woningverbetering (art. 7:255 en 7:255a) of het inhalen van art. 10a van de Uitvoeringswet. -/
@[artikel "7:251" 1]
def art7_251_nietig (verhogingenInTwaalfMaanden : Nat) (woningverbeteringOfInhaal : Bool) : Bool := decide (1 < verhogingenInTwaalfMaanden) && !woningverbeteringOfInhaal

vereist UitvoeringswetHuurprijzenWoonruimte art "10a" voor art7_251_nietig omdat "de ingroeihuur en het inhalen van een overgeslagen verhoging"

/-- **Kwam de verhoging vorig jaar twee maanden later, dan mag zij dit jaar gewoon weer op 1 juli.** Zo liggen er twee verhogingen binnen twaalf maanden; via een voorstel mag dat, met een beding is het nietig. -/
theorem art7_250_terugNaarJuli : let r : Verhogingsritme := { ingang := Datum.nr ⟨2023, 7, 1⟩, laatste := some (Datum.nr ⟨2025, 9, 1⟩), vorigTijdvak := 14 }; let juli := Datum.nr ⟨2026, 7, 1⟩
    r.kan juli = true ∧ r.kan (juli - 1) = false ∧ Verhogingsritme.kan { r with vorigTijdvak := 12 } juli = false ∧ Verhogingsritme.kan { r with vorigTijdvak := 12 } juli false true = true ∧ Verhogingsritme.kan { r with vorigTijdvak := 6 } (Datum.nr ⟨2026, 9, 1⟩) = true ∧
    Verhogingsritme.kan { r with vorigTijdvak := 6 } (Datum.nr ⟨2026, 8, 31⟩) = false ∧ art7_251_nietig 2 false = true ∧ art7_251_nietig 2 true = false ∧ art7_251_nietig 1 false = false := by decide +kernel

/-- **Zolang de schimmel van de huurcommissie er nog zit, blijft de huur gelijk**, ook voor wie een verhoging wil inhalen. In het eerste jaar mag de huur al een keer omhoog. -/
theorem art7_250_schimmel (r : Verhogingsritme) (d i : Dag) (b : Bool) : r.kan d true b = false ∧ ({ ingang := i } : Verhogingsritme).kan i = true := by
  simp [Verhogingsritme.kan, Verhogingsritme.vroegst]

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
  /-- a: een ingroeihuur: bij de aanvang afgesproken dat de huur in `maanden` stapsgewijs naar `eindhuur` gaat. `grens`: het bedrag van art. 3 lid 2 van de Uitvoeringswet bij de aanvang. -/
  | ingroei (maanden eindhuur grens : Nat)
  /-- b: de huur is op schriftelijk verzoek van de huurder niet verhoogd of verlaagd op `overgeslagen`. `anders`: dat ging niet via art. 7:252, 7:252b of 7:257. -/
  | overgeslagen (op : Dag) (opSchriftelijkVerzoek anders : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:252c: kan de verhuurder op deze grond een verhoging per dag `ingang` voorstellen? -/
@[artikel "7:252c"]
def Inhaalgrond.kan (g : Inhaalgrond) (zelfstandig : Bool) (ingang : Dag) : Bool := zelfstandig && match g with
  | .ingroei maanden eindhuur grens => decide (maanden ≤ 36) && decide (eindhuur ≤ grens)
  | .overgeslagen op verzoek anders => verzoek && anders && decide (ingang ≤ jarenLater op 3)

/-- **Een huurpauze die je zelf vroeg, kan de verhuurder tot drie jaar later inhalen.** Overgeslagen op 1 juli 2024: tot en met 1 juli 2027. Gaf hij de pauze uit zichzelf, dan niet. Een ingroeihuur mag hoogstens drie jaar duren. -/
theorem art7_252c_pauze (i : Dag) : let g := Inhaalgrond.overgeslagen (Datum.nr ⟨2024, 7, 1⟩); let j := Datum.nr ⟨2027, 7, 1⟩
    (g true true).kan true j = true ∧ (g true true).kan true (j + 1) = false ∧ (g false true).kan true j = false ∧ (g true false).kan true j = false ∧ (g true true).kan false j = false ∧
    (Inhaalgrond.ingroei 36 90000 90000).kan true i = true ∧ (Inhaalgrond.ingroei 37 90000 90000).kan true i = false ∧ (Inhaalgrond.ingroei 36 90001 90000).kan true i = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩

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
theorem art7_252b_pensioen (p : Nat) : let i : Inkomensdaling := { inkomenBijVerhoging := some 75000, inkomenPeiljaar := 70149 }
    i.kan = true ∧ Inkomensdaling.kan { i with inkomenPeiljaar := 70150 } = false ∧ Inkomensdaling.kan { i with inkomenBijVerhoging := some 65000, inkomenPeiljaar := 59504 } = true ∧ Inkomensdaling.kan { i with inkomenBijVerhoging := some 65000, inkomenPeiljaar := 60000 } = false ∧
    Inkomensdaling.kan { i with inkomenBijVerhoging := none, inkomenPeiljaar := p } = false ∧ Inkomensdaling.kan { i with gegevensVerstrekt := false } = false ∧ Inkomensdaling.kan { i with gegevensVerstrekt := false, verhuurderNietBenadeeld := true } = true ∧
    Inkomensdaling.kan { i with object := voorbeeldKamer } = false := by
  refine ⟨by decide, by decide, by decide, by decide, by simp [Inkomensdaling.kan], by decide, by decide, by decide⟩

/-- **Onderdeel 1° voegt niets toe**: wie onder het norminkomen van de huurtoeslag zit, zit in elk geval onder de laagste grens van de Uitvoeringswet. -/
theorem art7_252b_onderdeel1 (h : WetOpDeHuurtoeslag.Huishouden) (n : Nat) (m : Bool) (hn : 100 * n ≤ h.lid1) : n ≤ (UitvoeringswetHuurprijzenWoonruimte.art10_lid2_grenzen m).1 := by
  cases h <;> cases m <;> simp only [WetOpDeHuurtoeslag.Huishouden.lid1, UitvoeringswetHuurprijzenWoonruimte.art10_lid2_grenzen, ite_true, Bool.false_eq_true, ite_false] at * <;> omega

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

/-- Art. 7:253 lid 1–3 en 5: hoe het met de verhoging afloopt als alle termijnen om zijn. -/
@[artikel "7:253" 1, artikel "7:253" 2, artikel "7:253" 3, artikel "7:253" 5]
def Verhogingsverloop.uitkomst (v : Verhogingsverloop) : Verhogingsuitkomst :=
  let verhuurderOpTijd := v.verzoekVerhuurder.any (Huurcommissieverzoek.verhogingVerhuurder.opTijd v.ingang)
  if v.bezwaar.any (· < v.ingang) then (if verhuurderOpTijd then .huurcommissie else .geenVerhoging)
  else if v.betaalt then .overeengekomen
  else if v.voorstelAangetekend && verhuurderOpTijd then .huurcommissie
  else if v.herinnerd.any (· ≤ huurtermijnEinde v.ingang (.maanden 3)) then (if v.verzoekHuurder.any (Huurcommissieverzoek.verhogingHuurder.opTijd v.ingang) then .huurcommissie else .overeengekomen)
  else .geenVerhoging

/-- **Zwijgen en niet betalen is nog geen instemming**, maar na een aangetekende herinnering wel, als de huurder dan niet zelf naar de huurcommissie gaat. Voorstel per 1 juli 2026: herinneren kan tot en met 1 oktober, naar de commissie tot en met 1 november. -/
theorem art7_253_zwijgen : let v : Verhogingsverloop := { ingang := Datum.nr ⟨2026, 7, 1⟩ }; let herinnerd := { v with herinnerd := some (Datum.nr ⟨2026, 10, 1⟩) }
    v.uitkomst = .geenVerhoging ∧ Verhogingsverloop.uitkomst { v with betaalt := true } = .overeengekomen ∧ Verhogingsverloop.uitkomst herinnerd = .overeengekomen ∧ Verhogingsverloop.uitkomst { v with herinnerd := some (Datum.nr ⟨2026, 10, 2⟩) } = .geenVerhoging ∧
    Verhogingsverloop.uitkomst { herinnerd with verzoekHuurder := some (Datum.nr ⟨2026, 11, 1⟩) } = .huurcommissie ∧ Verhogingsverloop.uitkomst { herinnerd with verzoekHuurder := some (Datum.nr ⟨2026, 11, 2⟩) } = .overeengekomen := by decide +kernel

/-- **Maakt de huurder op tijd bezwaar, dan moet de verhuurder in actie komen**, binnen zes weken. Doet hij niets, dan blijft de huur gelijk. Bezwaar op de ingangsdag zelf is te laat. Een aangetekend voorstel geeft de verhuurder een kortere weg zonder herinnering. -/
theorem art7_253_bezwaar : let i := Datum.nr ⟨2026, 7, 1⟩; let v : Verhogingsverloop := { ingang := i, bezwaar := some (i - 1) }
    v.uitkomst = .geenVerhoging ∧ Verhogingsverloop.uitkomst { v with verzoekVerhuurder := some (Datum.nr ⟨2026, 8, 12⟩) } = .huurcommissie ∧ Verhogingsverloop.uitkomst { v with verzoekVerhuurder := some (Datum.nr ⟨2026, 8, 13⟩) } = .geenVerhoging ∧
    Verhogingsverloop.uitkomst { v with bezwaar := some i, betaalt := true } = .overeengekomen ∧ Verhogingsverloop.uitkomst { v with bezwaar := none, voorstelAangetekend := true, verzoekVerhuurder := some (Datum.nr ⟨2026, 8, 12⟩) } = .huurcommissie ∧
    Verhogingsverloop.uitkomst { v with bezwaar := none, verzoekVerhuurder := some (Datum.nr ⟨2026, 8, 12⟩) } = .geenVerhoging ∧ Verhogingsverloop.uitkomst { v with bezwaar := none, voorstelAangetekend := true, verzoekVerhuurder := some (Datum.nr ⟨2026, 8, 13⟩) } = .geenVerhoging := by decide +kernel

/-- **Wie de herinnering op de laatste dag krijgt, heeft nog een maand.** De termijn van de huurder loopt vanaf de ingangsdag, niet vanaf de brief. -/
theorem art7_253_eenMaand : let i := Datum.nr ⟨2026, 7, 1⟩
    huurtermijnEinde i (.maanden 3) = Datum.nr ⟨2026, 10, 1⟩ ∧ Huurcommissieverzoek.verhogingHuurder.uiterlijk i = some (maandenLater (huurtermijnEinde i (.maanden 3)) 1) := by decide +kernel

/-- Wat iemand bij zijn stukken moet voegen (art. 7:253 lid 1, 2 en 5). -/
@[artikel "7:253" 1, artikel "7:253" 2, artikel "7:253" 5]
inductive Verhogingsstuk where
  | afschriftVoorstel | verklaringHuurder | vervolgverklaringInspecteur | herinneringsbrief | bewijsAangetekend | inkomensgegevens
  deriving DecidableEq, Repr

/-- Art. 7:253 lid 1, 2 en 5: de stukken bij het verzoek. `weg`: wie het doet en langs welke weg. `inkomen`: het voorstel steunt op art. 7:252a en de huurder betwist het huishoudinkomen, de omvang van het huishouden of zijn bijzondere groep. -/
@[artikel "7:253" 1, artikel "7:253" 2, artikel "7:253" 5]
def Verhogingsverloop.stukken (v : Verhogingsverloop) (doorHuurder inkomen : Bool) : List Verhogingsstuk :=
  if doorHuurder then [.afschriftVoorstel, .herinneringsbrief] ++ (if inkomen then [.inkomensgegevens] else [])
  else if v.bezwaar.any (· < v.ingang) then [.afschriftVoorstel, .verklaringHuurder] ++ (if inkomen then [.vervolgverklaringInspecteur] else [])
  else [.afschriftVoorstel, .bewijsAangetekend]

/-- **Betwist de huurder zijn inkomen, dan moet de verhuurder terug naar de Belastingdienst.** Gaat de huurder zelf naar de commissie, dan levert hij de gegevens. -/
theorem art7_253_inkomen (i b : Dag) (h : b < i) (d : Bool) : let v : Verhogingsverloop := { ingang := i, bezwaar := some b }
    (v.stukken false true).contains .vervolgverklaringInspecteur = true ∧ (v.stukken false false).contains .vervolgverklaringInspecteur = false ∧ (v.stukken true true).contains .inkomensgegevens = true ∧ (v.stukken true true).contains .vervolgverklaringInspecteur = false ∧
    (({ v with bezwaar := none } : Verhogingsverloop).stukken false d).contains .bewijsAangetekend = true ∧ (v.stukken false d).contains .verklaringHuurder = true := by
  cases d <;> simp [Verhogingsverloop.stukken, h] <;> decide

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

/-- Art. 7:257 lid 1 en 3: telt dag `d` mee voor de huurvermindering? Vordert de huurder binnen zes maanden na zijn melding, dan alle dagen vanaf de melding; daarna alleen de laatste zes maanden. -/
@[artikel "7:257" 1, artikel "7:257" 3]
def art7_257_teltMee (gemeld gevorderd d : Dag) : Bool := decide (gemeld ≤ d) && (decide (gevorderd ≤ maandenLater gemeld 6) || decide (gevorderd ≤ maandenLater d 6))

/-- **Wie een jaar wacht met klagen bij de rechter, krijgt nog maar een half jaar terug.** Gemeld op 1 maart 2026: vorderen op 1 september levert alles op, op 1 maart 2027 alleen vanaf 1 september. -/
theorem art7_257_halfJaar : let m := Datum.nr ⟨2026, 3, 1⟩; let sep := Datum.nr ⟨2026, 9, 1⟩; let jaar := Datum.nr ⟨2027, 3, 1⟩
    art7_257_teltMee m sep m = true ∧ art7_257_teltMee m (sep + 1) m = false ∧ art7_257_teltMee m jaar (sep - 1) = false ∧ art7_257_teltMee m jaar sep = true ∧ art7_257_teltMee m jaar (m - 1) = false ∧ art7_257_teltMee m sep (m - 1) = false := by decide +kernel

/-- Is het beding vervallen zonder ooit te zijn toegepast, dan kan het voorstel meteen, ook op de dag van het verval. -/
theorem art7_248_nooitToegepast (d : Dag) : art7_248_voorstelMogelijk true (some d) none d = true ∧ art7_248_voorstelMogelijk true (some (d + 1)) none d = false := by
  simp [art7_248_voorstelMogelijk, Nat.not_succ_le_self]

/-- Voor een te hoog voorschot is de huurder nooit te laat; de huurcommissie hoeft de verhuurder alleen bij een verhoging van het verzoek te vertellen. -/
theorem art7_261_nooitTeLaat (v d : Dag) : Huurcommissieverzoek.voorschot.opTijd v d = true ∧ Huurcommissieverzoek.bedingverhoging.berichtAanVerhuurder = true ∧ Huurcommissieverzoek.verhogingHuurder.berichtAanVerhuurder = true ∧ Huurcommissieverzoek.voorschot.berichtAanVerhuurder = false := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Wie precies de hoogste middengrens verdiende, valt terug naar de laagste grens; een gelijk inkomen is geen daling. -/
theorem art7_252b_grens : let i : Inkomensdaling := { inkomenBijVerhoging := some 70149, inkomenPeiljaar := 65000 }
    i.kan = false ∧ Inkomensdaling.kan { i with inkomenPeiljaar := 59504 } = true ∧ Inkomensdaling.kan { i with inkomenBijVerhoging := some 59504, inkomenPeiljaar := 59504 } = false := by decide

end Wetgeving.BurgerlijkWetboek
