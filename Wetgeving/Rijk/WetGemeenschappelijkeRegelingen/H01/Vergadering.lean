import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.Gemeentewet.H05a.Geheimhouding
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Verantwoording
import Wetgeving.Rijk.WetOpenOverheid.H05.Uitzonderingen

/-!
# Wet gemeenschappelijke regelingen, art. 22 en 23: vergaderen en geheimhouden

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>

Art. 22 lid 1 haalt de vergaderregels uit de Gemeentewet; in hoofdstuk II, IV, VI en VII komen zij uit de Provinciewet (`Hoofdstuk.bron`). Hier wordt met de regels van die wetten zelf gerekend
(`Bronregeling.vergaderregels`).
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-! ## Welke regels (art. 22 lid 1) -/

/-- Vanaf wanneer art. 22 lid 1 ook art. 19a Gemeentewet noemt (Stb. 2026, 409 en 475). -/
@[artikel "22" 1]
def art22_lid1_met19a : Datum := ⟨2027, 1, 1⟩

/-- Art. 22 lid 1: geldt dit artikel van de Gemeentewet, of het artikel met hetzelfde nummer van de Provinciewet (art. 41, 52, 74 en 84 lid 1 onder f), voor de vergadering van het algemeen bestuur? "de artikelen 16, 17, 19, 20, 22, 26 en 28 tot en met 33". -/
@[artikel "22" 1]
def art22_lid1_noemt (artikel : String) (op : Datum) : Bool :=
  ["16", "17", "19", "20", "22", "26", "28", "29", "30", "31", "32", "32a", "33"].contains artikel || (artikel == "19a" && decide (art22_lid1_met19a.nr ≤ op.nr))

/-- **Een begroting mag achter gesloten deuren worden vastgesteld.** Art. 24 Gemeentewet verbiedt dat de raad, maar art. 22 noemt het niet. Ook art. 27 ontbreekt: stemmen zonder last is hier niet
voorgeschreven. -/
theorem art22_ontbreekt : ["21", "23", "24", "25", "27"].map (art22_lid1_noemt · ⟨2027, 1, 1⟩) = [false, false, false, false, false] ∧ art22_lid1_noemt "19a" ⟨2026, 12, 31⟩ = false ∧
    Gemeentewet.art24_magBesloten .begrotingOfJaarrekening = false ∧ ["16", "17", "19", "20", "22", "26", "28", "29", "30", "31", "32", "32a", "33"].all (art22_lid1_noemt · ⟨2027, 1, 1⟩) = true ∧
    art22_lid1_noemt "19a" ⟨2027, 1, 1⟩ = true := by decide +kernel

/-- De vergaderregels die art. 22 lid 1 van een andere wet leent. -/
@[artikel "22" 1]
structure Vergaderregels where
  /-- Art. 17: moet er worden vergaderd? -/
  vergadert : Nat → Gemeentewet.Art17_Aanleiding → Bool
  /-- Art. 20: mag dit onderwerp worden behandeld? -/
  behandelen : (tweedeVergadering onderwerpVanEerste : Bool) → (zitting aanwezig : Nat) → Bool
  /-- Art. 29: is de stemming geldig? -/
  geldig : Gemeentewet.Stemming → Bool
  /-- Art. 30: is er een volstrekte meerderheid? -/
  meerderheid : Gemeentewet.Stemming → Bool

/-- Art. 22 lid 1 en art. 41, 52, 74 en 84 lid 1 onder f: de regels zelf, per wet. `none`: de reglementen van waterschappen en de wet voor Caribisch Nederland staan nog niet in Lean. -/
@[artikel "22" 1, artikel "41" 1, artikel "52" 1, artikel "74" 1, artikel "84" 1]
def Bronregeling.vergaderregels : Bronregeling → Option Vergaderregels
  | .gemeentewet => some ⟨Gemeentewet.art17_vergadert, Gemeentewet.art20_magBehandelen, (Gemeentewet.art29_geldig ·), Gemeentewet.art30_meerderheid⟩
  | .provinciewet => some ⟨Provinciewet.art17_vergadert, Provinciewet.art20_magBehandelen, (Provinciewet.art29_geldig ·), Provinciewet.art30_meerderheid⟩
  | .reglementen | .wolbes => none

/-- **Voor het vergaderen maakt het niet uit of er een provincie meedoet**: de geleende artikelen van de twee wetten zeggen hetzelfde. -/
theorem vergaderregels_gelijk : Bronregeling.provinciewet.vergaderregels = Bronregeling.gemeentewet.vergaderregels ∧ Bronregeling.reglementen.vergaderregels.isNone = true := by
  have h : Provinciewet.art17_vergadert = Gemeentewet.art17_vergadert := by funext n a; cases a <;> rfl
  refine ⟨?_, rfl⟩
  simp only [Bronregeling.vergaderregels, h]
  rfl

/-- Art. 22 lid 1 met art. 17: moet het algemeen bestuur vergaderen? Op verzoek van een vijfde van de leden. -/
@[artikel "22" 1]
def moetVergaderen (h : Hoofdstuk) (leden : Nat) (a : Gemeentewet.Art17_Aanleiding) : Option Bool := h.bron.vergaderregels.map (·.vergadert leden a)

/-- Art. 22 lid 1 met art. 20: mag het algemeen bestuur dit onderwerp behandelen? -/
@[artikel "22" 1]
def magBehandelen (h : Hoofdstuk) (tweedeVergadering onderwerpVanEerste : Bool) (zitting aanwezig : Nat) : Option Bool :=
  h.bron.vergaderregels.map (·.behandelen tweedeVergadering onderwerpVanEerste zitting aanwezig)

/-- **In een klein algemeen bestuur kan elk tweede lid een vergadering afdwingen.** Bij zes leden is één verzoek te weinig en twee genoeg; om te vergaderen moeten er vier zijn. Komen die niet, dan kan het
in de tweede vergadering met één lid. -/
theorem kleinBestuur (h : Hoofdstuk) (hb : h.bron = .gemeentewet ∨ h.bron = .provinciewet) : moetVergaderen h 6 (.verzoek 1 true) = some false ∧ moetVergaderen h 6 (.verzoek 2 true) = some true ∧
    moetVergaderen h 6 (.verzoek 2 false) = some false ∧ magBehandelen h false false 6 3 = some false ∧ magBehandelen h false false 6 4 = some true ∧ magBehandelen h true true 6 1 = some true ∧
    magBehandelen h true false 6 1 = some false := by rcases hb with hb | hb <;> simp only [moetVergaderen, magBehandelen, hb] <;> decide

/-! ## Stemmen met meervoudig stemrecht (art. 13 lid 4 en 22 lid 1) -/

/-- Een stemming in het algemeen bestuur. -/
@[artikel "13" 4, artikel "22" 1]
structure Stemming where
  /-- Geteld in leden. -/
  leden : Gemeentewet.Stemming
  /-- Geteld in stemmen (art. 13 lid 4 onder b). -/
  stemmenVoor : Nat
  stemmenTegen : Nat
  /-- Art. 13 lid 4 onder c: de regeling vraagt voor dit besluit een gekwalificeerde meerderheid: minstens dit deel van de uitgebrachte stemmen, als teller en noemer. -/
  gekwalificeerd : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- Art. 22 lid 1 met art. 29 en 30 van de Gemeentewet of de Provinciewet: het voorstel is aangenomen. De opkomst telt in leden, de meerderheid in stemmen. Interpretatiekeuze: art. 30 spreekt van "de volstrekte meerderheid van hen
die een stem hebben uitgebracht"; met meervoudig stemrecht zijn dat de uitgebrachte stemmen. -/
@[artikel "13" 4, artikel "22" 1]
def Stemming.aangenomen (s : Stemming) (h : Hoofdstuk := .gemeenten) : Option Bool :=
  h.bron.vergaderregels.map fun r => r.geldig s.leden && r.meerderheid { s.leden with voor := s.stemmenVoor, tegen := s.stemmenTegen } &&
    s.gekwalificeerd.all fun (teller, noemer) => decide (teller * (s.stemmenVoor + s.stemmenTegen) ≤ noemer * s.stemmenVoor)

/-- **Met één stem per lid is het gewoon de raadsregel; met meer stemmen kan een minderheid van de leden winnen.** -/
theorem stemming_alsRaad (l : Gemeentewet.Stemming) : (Stemming.mk l l.voor l.tegen none).aangenomen = some (Gemeentewet.art29_geldig l && Gemeentewet.art30_meerderheid l) ∧
    (Stemming.mk l l.voor l.tegen none).aangenomen .provincies = some (Provinciewet.art29_geldig l && Provinciewet.art30_meerderheid l) ∧
    (Stemming.mk ⟨5, 5, 0, 2, 3, 0⟩ 4 3 none).aangenomen = some true ∧ (Stemming.mk ⟨5, 5, 0, 2, 3, 0⟩ 2 3 none).aangenomen = some false := by
  have h1 : Hoofdstuk.gemeenten.bron = .gemeentewet := by decide
  have h2 : Hoofdstuk.provincies.bron = .provinciewet := by decide
  refine ⟨by simp [Stemming.aangenomen, h1, Bronregeling.vergaderregels], by simp [Stemming.aangenomen, h2, Bronregeling.vergaderregels], by decide, by decide⟩

/-- Twee derde eisen helpt: vier tegen drie is dan te weinig, vier tegen twee genoeg. Te weinig opkomst maakt elke stemming ongeldig. -/
theorem stemming_gekwalificeerd : let l : Gemeentewet.Stemming := ⟨7, 7, 0, 4, 3, 0⟩
    (Stemming.mk l 4 3 (some (2, 3))).aangenomen = some false ∧ (Stemming.mk l 4 2 (some (2, 3))).aangenomen = some true ∧ (Stemming.mk { l with voor := 2, tegen := 1 } 4 2 none).aangenomen = some false ∧
    (Stemming.mk l 4 2 none).aangenomen .waterschappen = none := by decide

/-! ## Openbaar of besloten (art. 22 lid 2–5) -/

/-- Art. 22 lid 2: het bestuur vergadert "jaarlijks tenminste tweemaal". -/
@[artikel "22" 2]
def vaakGenoegVergaderd (v : Vorm) (ditJaar : Nat) : Bool := !v.eigenBestuur || decide (2 ≤ ditJaar)

/-- Eén vergadering per jaar is te weinig, voor elk van de drie vormen. -/
theorem vaakGenoeg (v : Vorm) (h : v.eigenBestuur = true) : [0, 1, 2, 3].map (vaakGenoegVergaderd v) = [false, false, true, true] ∧ vaakGenoegVergaderd .centrum 0 = true := by
  cases v <;> first | decide | exact absurd h (by decide)

/-- Art. 22 lid 3 en 23 lid 5: zijn vergaderingen in beginsel openbaar? Bij het algemeen bestuur altijd, bij een gemeenschappelijk orgaan als raden de regeling (mede) troffen. Over de
bedrijfsvoeringsorganisatie zegt de wet niets. -/
@[artikel "22" 3, artikel "23" 5, artikel "128" 3, artikel "128" 7]
def inBeginselOpenbaar (v : Vorm) (g : Getroffen) : Bool :=
  match v with
  | .openbaarLichaam => true
  | .gemeenschappelijkOrgaan => g == .alleenRaden || g == .medeRaden
  | _ => false

/-- **Colleges kunnen buiten het zicht samenwerken**: hun gemeenschappelijk orgaan en hun bedrijfsvoeringsorganisatie hoeven niet openbaar te vergaderen, hun openbaar lichaam wel. -/
theorem openbaar_colleges : [Vorm.openbaarLichaam, .gemeenschappelijkOrgaan, .bedrijfsvoeringsorganisatie].map (inBeginselOpenbaar · .alleenColleges) = [true, false, false] ∧
    ∀ g : Getroffen, inBeginselOpenbaar .gemeenschappelijkOrgaan g = true ↔ (g = .alleenRaden ∨ g = .medeRaden) := by
  refine ⟨by decide, fun g => by cases g <;> decide⟩

/-- Art. 22 lid 4 en 5: is de vergadering besloten? Eerst gaan de deuren dicht, op verzoek van een vijfde van de aanwezigen of als de voorzitter het nodig vindt; daarna beslist het algemeen bestuur. Het
is de regel van art. 23 lid 2 en 3 Gemeentewet. -/
@[artikel "22" 4, artikel "22" 5]
def besloten (aanwezig verzoekers : Nat) (voorzitterNodig bestuurBeslist : Bool) : Bool :=
  Gemeentewet.art23_besloten (Gemeentewet.art23_lid2_deurenDicht aanwezig verzoekers voorzitterNodig) bestuurBeslist

/-- De voorzitter kan de deuren laten sluiten, maar niet dicht houden. -/
theorem besloten_bestuurBeslist (n v : Nat) (b : Bool) : besloten n v true b = b ∧ besloten 6 2 false true = true ∧ besloten 6 1 false true = false ∧ besloten n v b false = false := by
  refine ⟨by simp [besloten, Gemeentewet.art23_besloten, Gemeentewet.art23_lid2_deurenDicht], by decide, by decide, by simp [besloten, Gemeentewet.art23_besloten]⟩

/-! ## Elektronisch vergaderen (vanaf 2027) -/

/-- Art. 22 lid 1 met art. 19a Gemeentewet: kan het algemeen bestuur op deze dag elektronisch vergaderen? -/
@[artikel "22" 1]
def magElektronisch (v : Gemeentewet.ElektronischeVergadering) (op : Datum) : Bool := art22_lid1_noemt "19a" op && v.toegestaan op

/-- **Samenwerkingsverbanden kunnen op dezelfde dag als de raad digitaal gaan vergaderen**: 1 januari 2027. -/
theorem elektronisch_alsRaad (v : Gemeentewet.ElektronischeVergadering) : magElektronisch v ⟨2027, 1, 1⟩ = v.voldoet ∧ magElektronisch v ⟨2026, 12, 31⟩ = false := by
  have h : art22_lid1_noemt "19a" ⟨2027, 1, 1⟩ = true := by decide +kernel
  simp [magElektronisch, h, Gemeentewet.art19a_vanaf2027 v]

/-- De leden van art. 22 zoals zij vanaf 2027 heten, na de vernummering door Stb. 2026, 409. -/
@[artikel "22" 4, artikel "22" 5]
inductive Lid2027 where
  | openbaar | digitaalTeVolgen | deurenDicht | besluitBesloten
  deriving DecidableEq, Repr

/-- Hun nummers vanaf 2027. -/
@[artikel "22" 4, artikel "22" 5]
def Lid2027.nummer : Lid2027 → Nat
  | .openbaar => 3
  | .digitaalTeVolgen => 4
  | .deurenDicht => 5
  | .besluitBesloten => 6

/-- Wat bij een digitale vergadering "niet van toepassing" is: "Het vierde en het vijfde lid". -/
@[artikel "22" 4]
def buitenToepassingDigitaal : List Nat := [4, 5]

/-- **De nieuwe tekst schakelt zichzelf uit.** Zij is geschreven met de oude nummers. Letterlijk vervalt bij een digitale vergadering juist de plicht om haar uit te zenden (het nieuwe lid 4), en blijft lid 6
staan. Ook art. 25 lid 6 noemt vanaf 2027 de verkeerde leden: "derde, vierde en vijfde". -/
@[verkeerdeVerwijzing in "22" lid 4, staat "22" lid 4 en "22" lid 5, bedoeld "22" lid 5 en "22" lid 6 vanaf "2027-01-01",
  verkeerdeVerwijzing in "25" lid 6, staat "22" lid 3 en "22" lid 4 en "22" lid 5, bedoeld "22" lid 3 en "22" lid 5 en "22" lid 6 vanaf "2027-01-01"]
theorem lid4_verkeerdeNummers : buitenToepassingDigitaal.contains Lid2027.digitaalTeVolgen.nummer = true ∧ buitenToepassingDigitaal.contains Lid2027.deurenDicht.nummer = true ∧
    buitenToepassingDigitaal.contains Lid2027.besluitBesloten.nummer = false ∧ [3, 4, 5].contains Lid2027.besluitBesloten.nummer = false ∧ [3, 4, 5].contains Lid2027.openbaar.nummer = true := by decide

/-! ## Geheimhouding (art. 23) -/

/-- Wie geheimhouding oplegt (art. 23 lid 1 en 2). -/
@[artikel "23" 1, artikel "23" 2]
inductive GeheimDoor where
  | algemeenBestuur | dagelijksBestuur | voorzitter
  /-- Een commissie van art. 24 of 25. -/
  | commissie
  deriving DecidableEq, Repr

/-- Een opgelegde geheimhouding. -/
@[artikel "23" 1, artikel "23" 2, artikel "23" 3, artikel "23" 4]
structure Geheimhouding where
  door : GeheimDoor
  belang : WetOpenOverheid.Uitzonderingsgrond
  /-- Lid 1: opgelegd in een besloten vergadering. -/
  inBeslotenVergadering : Bool := false
  /-- Lid 2: het gaat om stukken die de oplegger aan het algemeen bestuur of leden daarvan geeft. -/
  eigenStukken : Bool := false
  /-- Lid 2: er is op de stukken melding van gemaakt. -/
  opStukVermeld : Bool := false
  /-- Lid 3: de stukken gingen naar het algemeen bestuur zelf, niet alleen naar enkele leden. -/
  aanAlgemeenBestuur : Bool := true
  deriving DecidableEq, Repr

/-- Art. 23 lid 1 en 2: is de geheimhouding geldig opgelegd? De tekst verwijst naar "de belangen, genoemd in artikel 5.1 van de Wet open overheid", zonder een lid te noemen. -/
@[artikel "23" 1, artikel "23" 2, artikel "23" 5, artikel "128" 7]
def Geheimhouding.geldig (g : Geheimhouding) : Bool :=
  g.belang.magWeigeren .gewoon false && if g.door == .algemeenBestuur then g.inBeslotenVergadering else g.eigenStukken && g.opStukVermeld

/-- **Een samenwerkingsverband kan meer geheim houden dan de gemeente zelf.** De restgrond "onevenredige benadeling" (art. 5.1 lid 5 Woo) telt hier mee, in art. 87 Gemeentewet niet. -/
theorem geheim_ruimerDanGemeente : (Geheimhouding.mk .algemeenBestuur (.onevenredigeBenadeling true) true false false true).geldig = true ∧
    Gemeentewet.art87_mag (.orgaan .raad) true (.onevenredigeBenadeling true) = false := by decide

/-- Elke eis telt: het algemeen bestuur in een besloten vergadering, een ander alleen voor eigen stukken en met een melding erop, en steeds een belang uit de Woo. -/
theorem geheim_elkeEis (b e m a : Bool) (d : GeheimDoor) (hd : d ≠ .algemeenBestuur) : (Geheimhouding.mk .algemeenBestuur .levenssfeer b e m a).geldig = b ∧
    (Geheimhouding.mk d .levenssfeer b e m a).geldig = (e && m) ∧ (Geheimhouding.mk .algemeenBestuur (.onevenredigeBenadeling false) true e m a).geldig = false := by
  cases d <;> first | exact absurd rfl hd | (cases b <;> cases e <;> cases m <;> cases a <;> decide)

/-- Een vergadering, met wie er is (art. 23 lid 3 en 4). -/
@[artikel "23" 3, artikel "23" 4]
structure Presentie where
  zitting : Nat
  aanwezig : Nat
  stemmenTotaal : Nat
  stemmenAanwezig : Nat
  deriving DecidableEq, Repr

/-- Art. 23 lid 3 en 4: bezocht door meer dan de helft van de zitting hebbende leden, samen goed voor meer dan de helft van de stemmen. -/
@[artikel "23" 3, artikel "23" 4]
def Presentie.genoeg (p : Presentie) : Bool := Gemeentewet.art20_quorum p.zitting p.aanwezig && decide (p.stemmenTotaal < 2 * p.stemmenAanwezig)

/-- Bij meervoudig stemrecht zijn genoeg leden niet altijd genoeg stemmen, en omgekeerd. -/
theorem presentie_beide : (Presentie.mk 6 4 12 6).genoeg = false ∧ (Presentie.mk 6 3 12 9).genoeg = false ∧ (Presentie.mk 6 4 12 7).genoeg = true := by decide

/-- Art. 23 lid 3: geldt de geheimhouding nog na de eerstvolgende vergadering? Van een ander orgaan vervalt zij zonder bekrachtiging in een vergadering met genoeg leden en stemmen. Voor stukken aan enkele
leden geldt dat niet. -/
@[artikel "23" 3]
def Geheimhouding.naVergadering (g : Geheimhouding) (bekrachtigd : Bool) (p : Presentie) : Bool := g.geldig && (g.door == .algemeenBestuur || !g.aanAlgemeenBestuur || (bekrachtigd && p.genoeg))

/-- **Doet het algemeen bestuur niets, dan zijn de stukken van het dagelijks bestuur na één vergadering niet meer geheim.** In de Gemeentewet blijft een geheim van het college juist staan tot de raad het
opheft (art. 89 lid 3 en 4). -/
theorem geheim_vervalt (p : Presentie) : let g : Geheimhouding := ⟨.dagelijksBestuur, .levenssfeer, false, true, true, true⟩
    g.geldig = true ∧ g.naVergadering false p = false ∧ g.naVergadering true p = p.genoeg ∧ { g with aanAlgemeenBestuur := false }.naVergadering false p = true ∧
    ({ g with door := .algemeenBestuur, inBeslotenVergadering := true } : Geheimhouding).naVergadering false p = true := by
  simp only [Geheimhouding.naVergadering]; refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> cases p.genoeg <;> decide

/-- Art. 23 lid 1, 4: wie de geheimhouding opheft. Is de zaak aan het algemeen bestuur voorgelegd, dan alleen dat, in een vergadering met genoeg leden en stemmen; anders wie haar oplegde. -/
@[artikel "23" 1, artikel "23" 4]
def Geheimhouding.kanOpheffen (g : Geheimhouding) (voorgelegd : Bool) (door : GeheimDoor) (p : Presentie) : Bool :=
  if g.door == .algemeenBestuur then door == .algemeenBestuur
  else if voorgelegd then door == .algemeenBestuur && p.genoeg else door == g.door

/-- Wie een stuk voorlegt, raakt de zeggenschap over het geheim kwijt. -/
theorem geheim_opheffen (p : Presentie) (g : Geheimhouding) (h : g.door = .voorzitter) : g.kanOpheffen false .voorzitter p = true ∧ g.kanOpheffen true .voorzitter p = false ∧
    g.kanOpheffen true .algemeenBestuur p = p.genoeg ∧ g.kanOpheffen false .algemeenBestuur p = false ∧ { g with door := .algemeenBestuur }.kanOpheffen true .algemeenBestuur p = true := by
  simp [Geheimhouding.kanOpheffen, h]

end Wetgeving.WetGemeenschappelijkeRegelingen
