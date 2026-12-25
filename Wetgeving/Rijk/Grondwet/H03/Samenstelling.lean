import Wetgeving.Rijk.Grondwet.H03.Werkwijze

/-!
# Grondwet, hoofdstuk 3 § 1 (art. 51–64): inrichting en samenstelling van de Staten-Generaal

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>
-/

namespace Wetgeving.Grondwet

open Wetgeving.Kalender

/-! ## Art. 51–53: zetels, zittingsduur en kiesstelsel -/

/-- Art. 51 lid 1: de twee kamers. -/
@[artikel "51" 1]
inductive Kamer where
  | tweede | eerste
  deriving DecidableEq, Repr

/-- Art. 51 lid 2 en 3: honderdvijftig en vijfenzeventig leden. -/
@[artikel "51" 2, artikel "51" 3]
def art51_leden : Kamer → Nat
  | .tweede => 150
  | .eerste => 75

/-- De verenigde vergadering telt 225 leden, waarvan twee derde uit de Tweede Kamer komt. -/
theorem art51_verenigd : art51_leden .tweede + art51_leden .eerste = 225 ∧
    3 * art51_leden .tweede = 2 * (art51_leden .tweede + art51_leden .eerste) := by decide

/-- Art. 52: vier jaren. Geeft de wet provinciale staten een andere zittingsduur, dan volgt de Eerste Kamer. -/
@[artikel "52" 1, artikel "52" 2]
def art52_zittingsduur (provincialeStaten : Nat) : Kamer → Nat
  | .tweede => 4
  | .eerste => provincialeStaten

/-- Bij de gewone zittingsduur van provinciale staten (art. 129 lid 4) zitten beide kamers vier jaren. -/
theorem art52_lid1 (k : Kamer) : art52_zittingsduur 4 k = 4 := by cases k <;> rfl

/-- Art. 53 lid 1: evenredige vertegenwoordiging "binnen door de wet te stellen grenzen". -/
@[artikel "53" 1]
def art53_lid1_grenzen : Opdracht := ⟨.wetZelf, false⟩

vereist Kieswet art "P 5" voor art53_lid1_grenzen omdat "de kiesdeler"
vereist Kieswet art "P 7" voor art53_lid1_grenzen omdat "de verdeling van de restzetels"

/-- Hoe een verkiezing wordt gehouden. -/
@[artikel "53"]
structure Verkiezing where
  evenredig : Bool
  geheim : Bool
  deriving DecidableEq, Repr

/-- Art. 53 lid 1 en 2: evenredig en geheim. Een districtenstelsel zonder evenredigheid vraagt dus een grondwetswijziging. -/
@[artikel "53" 1, artikel "53" 2]
def art53_nageleefd (v : Verkiezing) : Bool := v.evenredig && v.geheim

/-! ## Art. 54 en 56: kiezen en gekozen worden -/

/-- Een veroordeling die het kiesrecht kan kosten. -/
@[artikel "54" 2]
structure Veroordeling where
  /-- Waar het delict als grond voor uitsluiting is aangewezen. -/
  delictAangewezenBij : Grondslag
  onherroepelijk : Bool
  /-- Duur van de opgelegde vrijheidsstraf in maanden. -/
  vrijheidsstrafMaanden : Nat
  ontzetVanKiesrecht : Bool
  deriving DecidableEq, Repr

/-- Art. 54 lid 2: uitgesloten is wie "wegens het begaan van een daartoe bij de wet aangewezen delict bij onherroepelijke
rechterlijke uitspraak is veroordeeld tot een vrijheidsstraf van ten minste een jaar en hierbij tevens is ontzet van het
kiesrecht". -/
@[artikel "54" 2]
def art54_lid2_uitgesloten (v : Veroordeling) : Bool :=
  bijDeWet v.delictAangewezenBij && v.onherroepelijk && decide (12 ≤ v.vrijheidsstrafMaanden) && v.ontzetVanKiesrecht

vereist WetboekVanStrafrecht art "28" voor art54_lid2_uitgesloten omdat "ontzetting van het kiesrecht"
vereist Kieswet art "B 5" voor art54_lid2_uitgesloten omdat "uitsluiting van het kiesrecht"

/-- Detentie alleen kost niemand het kiesrecht, hoe lang de straf ook is. -/
theorem art54_lid2_ontzettingVereist (v : Veroordeling) (h : v.ontzetVanKiesrecht = false) :
    art54_lid2_uitgesloten v = false := by simp [art54_lid2_uitgesloten, h]

/-- Een mogelijke kiezer of kandidaat. -/
@[artikel "54"]
structure Kiezer where
  nederlander : Bool
  geboren : Datum
  /-- Woont in Nederland, ook in het Caribische deel. -/
  ingezetene : Bool
  /-- Lid 1: een bij de wet bepaalde uitzondering voor Nederlanders die geen ingezetenen zijn. -/
  wettelijkeUitzondering : Bool := false
  veroordelingen : List Veroordeling := []
  deriving DecidableEq, Repr

/-- Uitgesloten door een van de veroordelingen. -/
def Kiezer.uitgesloten (k : Kiezer) : Bool := k.veroordelingen.any art54_lid2_uitgesloten

/-- Art. 54: het kiesrecht voor de Tweede Kamer op dag `op`. De Grondwet zegt niet op welke dag de leeftijd telt; volgens de
Kieswet is dat de dag van de stemming. -/
@[artikel "54" 1, artikel "54" 2]
def art54_kiesgerechtigd (k : Kiezer) (op : Datum) : Bool :=
  k.nederlander && Datum.leeftijdBereikt k.geboren op 18 && !(!k.ingezetene && k.wettelijkeUitzondering) && !k.uitgesloten

/-- De wet kan voor Nederlanders in Nederland geen andere uitzondering maken dan die van lid 2: `wettelijkeUitzondering` werkt
alleen tegen niet-ingezetenen. -/
theorem art54_lid1_ingezetene (k : Kiezer) (op : Datum) (b : Bool) (h : k.ingezetene = true) :
    art54_kiesgerechtigd { k with wettelijkeUitzondering := b } op = art54_kiesgerechtigd k op := by
  simp [art54_kiesgerechtigd, h, Kiezer.uitgesloten]

/-- Art. 56: "Om lid van de Staten-Generaal te kunnen zijn is vereist dat men Nederlander is, de leeftijd van achttien jaar
heeft bereikt en niet is uitgesloten van het kiesrecht." -/
@[artikel "56"]
def art56_kanLidZijn (nederlander achttien uitgesloten : Bool) : Bool := nederlander && achttien && !uitgesloten

/-- Art. 56 toegepast op een persoon. Interpretatiekeuze: "uitgesloten van het kiesrecht" zijn de woorden van art. 54 lid 2,
dus alleen wie door de rechter is ontzet. In de ruimere lezing valt ook af wie als niet-ingezetene niet mag stemmen. -/
@[artikel "56"]
def Kiezer.verkiesbaar (k : Kiezer) (op : Datum) : Bool :=
  art56_kanLidZijn k.nederlander (Datum.leeftijdBereikt k.geboren op 18) k.uitgesloten

/-- Wie mag stemmen, mag op dezelfde dag ook lid zijn. -/
theorem art56_ruimerDanArt54 (k : Kiezer) (op : Datum) (h : art54_kiesgerechtigd k op = true) :
    k.verkiesbaar op = true := by
  simp only [art54_kiesgerechtigd, Bool.and_eq_true] at h
  simp only [Kiezer.verkiesbaar, art56_kanLidZijn, Bool.and_eq_true]
  exact ⟨⟨h.1.1.1, h.1.1.2⟩, h.2⟩

/-- Omgekeerd niet: een Nederlander buiten Nederland voor wie de wet een uitzondering maakt, mag niet stemmen maar kan wel
Kamerlid worden. -/
example : art54_kiesgerechtigd ⟨true, ⟨1980, 1, 1⟩, false, true, []⟩ ⟨2024, 2, 9⟩ = false ∧
    Kiezer.verkiesbaar ⟨true, ⟨1980, 1, 1⟩, false, true, []⟩ ⟨2024, 2, 9⟩ = true := by decide

/-! ## Art. 55: de Eerste Kamer -/

/-- Art. 55 lid 1: wie de Eerste Kamer kiest. -/
@[artikel "55" 1]
inductive KiezerEersteKamer where
  | lidProvincialeStaten
  /-- Kiescollege voor Nederlanders die geen ingezetenen zijn (lid 2). -/
  | lidKiescollegeNietIngezetenen
  /-- Kiescollege in een Caribisch openbaar lichaam (art. 132a lid 3). -/
  | lidKiescollegeCaribisch
  /-- Ieder ander, ook een raadslid of een lid van de eilandsraad. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 55 lid 1: "gekozen door de leden van provinciale staten en de leden van de kiescolleges". -/
@[artikel "55" 1]
def art55_lid1_kiest : KiezerEersteKamer → Bool
  | .ander => false
  | _ => true

/-- Art. 55 lid 1: binnen drie maanden na de verkiezing van provinciale staten, "behoudens in geval van ontbinding der
kamer". -/
@[artikel "55" 1]
def art55_lid1_tijdig (statenverkiezing kamerverkiezing : Dag) (naOntbinding : Bool) : Bool :=
  naOntbinding ||
    (decide (statenverkiezing ≤ kamerverkiezing) && decide (kamerverkiezing ≤ maandenLater statenverkiezing 3))

/-- Statenverkiezing van 15 maart 2023, Eerste Kamer op 30 mei 2023: op tijd. -/
example : art55_lid1_tijdig (Datum.nr ⟨2023, 3, 15⟩) (Datum.nr ⟨2023, 5, 30⟩) false = true := by decide +kernel

/-- Art. 55 lid 2: het kiescollege wordt gekozen door Nederlanders die geen ingezetenen zijn en die voldoen aan de vereisten
voor de Tweede Kamer. "Voor het lidmaatschap gelden dezelfde vereisten." -/
@[artikel "55" 2]
def art55_lid2_kiesgerechtigd (k : Kiezer) (op : Datum) : Bool := !k.ingezetene && art54_kiesgerechtigd k op

vereist Kieswet art "Pa 2" voor art55_lid2_kiesgerechtigd omdat "kiesrecht voor het kiescollege voor niet-ingezetenen"

/-- Niemand stemt langs twee wegen: wie voor het kiescollege van lid 2 kiest, is geen ingezetene en kiest dus geen
provinciale staten (art. 129 lid 1). -/
theorem art55_lid2_nietIngezeten (k : Kiezer) (op : Datum) (h : art55_lid2_kiesgerechtigd k op = true) :
    k.ingezetene = false := by
  simp only [art55_lid2_kiesgerechtigd, Bool.and_eq_true] at h
  simpa using h.1

/-! ## Art. 57, 57a en 61 lid 2: onverenigbaarheden en vervanging -/

/-- Betrekkingen die van belang zijn voor het lidmaatschap van een kamer. -/
@[artikel "57", artikel "61" 2]
inductive Betrekking where
  | lidTweedeKamer | lidEersteKamer
  | minister | staatssecretaris
  | lidRaadVanState | lidAlgemeneRekenkamer
  | nationaleOmbudsman | substituutOmbudsman
  | lidHogeRaad | procureurGeneraalHogeRaad | advocaatGeneraalHogeRaad
  /-- Griffier of andere ambtenaar van een kamer (art. 61 lid 2). -/
  | griffierOfAmbtenaarKamer
  | koning
  /-- Een andere openbare betrekking (lid 4). -/
  | andereOpenbareBetrekking
  deriving DecidableEq, Repr

/-- Art. 57 lid 1 en 2 en art. 61 lid 2: de Grondwet zelf verbiedt de combinatie met het lidmaatschap van kamer `k`. -/
@[artikel "57" 1, artikel "57" 2, artikel "61" 2]
def art57_onverenigbaar (k : Kamer) : Betrekking → Bool
  | .lidTweedeKamer => k == .eerste
  | .lidEersteKamer => k == .tweede
  | .koning | .andereOpenbareBetrekking => false
  | _ => true

/-- Art. 57 lid 3: een minister of staatssecretaris die zijn ambt ter beschikking heeft gesteld, mag het combineren "totdat
omtrent die beschikbaarstelling is beslist". -/
@[artikel "57" 3]
def art57_lid3_uitzondering (terBeschikkingGesteld beslist : Bool) : Betrekking → Bool
  | .minister | .staatssecretaris => terBeschikkingGesteld && !beslist
  | _ => false

/-- Art. 57: mag een lid van kamer `k` deze betrekking hebben? `verbodenBij` zegt of en waar een andere openbare betrekking is
uitgesloten; lid 4 laat dat alleen aan de wet. -/
@[artikel "57"]
def art57_verenigbaar (k : Kamer) (b : Betrekking) (terBeschikkingGesteld beslist : Bool) (verbodenBij : Grondslag) : Bool :=
  (!art57_onverenigbaar k b || art57_lid3_uitzondering terBeschikkingGesteld beslist b) &&
    !(b == .andereOpenbareBetrekking && bijDeWet verbodenBij)

vereist WetIncompatibiliteiten art "1" voor art57_verenigbaar omdat "andere openbare betrekkingen"

/-- Een zittende minister kan geen Kamerlid zijn, een demissionaire wel, tot over zijn ontslag is beslist. -/
theorem art57_minister (k : Kamer) (g : Grondslag) :
    art57_verenigbaar k .minister false false g = false ∧ art57_verenigbaar k .minister true false g = true ∧
      art57_verenigbaar k .minister true true g = false := by
  cases k <;> cases g <;> decide

/-- Voor de Raad van State, de Rekenkamer, de ombudsman en de Hoge Raad helpt het niet om het ambt ter beschikking te stellen. -/
theorem art57_lid3_alleenBewindspersonen (k : Kamer) (b : Betrekking) (t s : Bool) (g : Grondslag)
    (h : art57_onverenigbaar k b = true) (hv : art57_verenigbaar k b t s g = true) :
    b = .minister ∨ b = .staatssecretaris := by
  cases b <;> simp_all [art57_verenigbaar, art57_lid3_uitzondering]

/-- De Grondwet noemt de Koning niet: art. 57 verbiedt hem het lidmaatschap van een kamer niet (zie `BEVINDINGEN.md`). -/
theorem art57_koningNietGenoemd (k : Kamer) (g : Grondslag) : art57_verenigbaar k .koning false false g = true := by
  cases k <;> cases g <;> rfl

/-- Art. 57a: redenen voor tijdelijke vervanging. -/
@[artikel "57a"]
inductive Vervangingsgrond where
  | zwangerschapEnBevalling | ziekte
  | andere
  deriving DecidableEq, Repr

/-- Art. 57a: "De wet regelt de tijdelijke vervanging van een lid van de Staten-Generaal wegens zwangerschap en bevalling,
alsmede wegens ziekte." Voor een andere reden, zoals zorgverlof, geeft de Grondwet geen vervanging. -/
@[artikel "57a"]
def art57a_vervanging (regeling : Grondslag) : Vervangingsgrond → Bool
  | .zwangerschapEnBevalling | .ziekte => Wetsterm.regelen.toegestaan regeling
  | .andere => false

vereist Kieswet art "X 10" voor art57a_vervanging omdat "tijdelijk ontslag en vervanging"

/-! ## Art. 58–63: geloofsbrieven, kiesrecht, eed, voorzitter en vergoeding -/

/-- Waarover bij de geloofsbrieven geschil kan ontstaan. -/
@[artikel "58"]
inductive Verkiezingsgeschil where
  | geloofsbrieven | verkiezingZelf
  deriving DecidableEq, Repr

/-- Art. 58: elke kamer onderzoekt de geloofsbrieven "van haar nieuwbenoemde leden" en beslist beide soorten geschillen. De
rechter en de andere kamer doen dat niet. -/
@[artikel "58"]
def art58_beslist (benoemdIn beslisser : Kamer) (_ : Verkiezingsgeschil) : Bool := benoemdIn == beslisser

vereist Kieswet art "V 4" voor art58_beslist omdat "onderzoek van de geloofsbrief"

/-- Art. 59: "Alles, wat verder het kiesrecht en de verkiezingen betreft, wordt bij de wet geregeld." -/
@[artikel "59"]
def art59_kiesrecht : Opdracht := ⟨.regelen, true⟩

vereist Kieswet voor art59_kiesrecht omdat "kiesrecht en verkiezingen"

/-- Art. 61 lid 1: de voorzitter komt "uit de leden"; lid 2: de griffier is juist geen lid. -/
@[artikel "61" 1, artikel "61" 2]
def art61_benoembaar (alsVoorzitter lidVanDezeKamer lidVanAndereKamer : Bool) : Bool :=
  if alsVoorzitter then lidVanDezeKamer else !lidVanDezeKamer && !lidVanAndereKamer

/-- Art. 62: "De voorzitter van de Eerste Kamer heeft de leiding van de verenigde vergadering." -/
@[artikel "62"]
def art62_leiding : Vergadering → Kamer
  | .tweedeKamer => .tweede
  | .eersteKamer | .verenigdeVergadering => .eerste

/-- Art. 63: geldelijke voorzieningen voor (gewezen) leden en nabestaanden vragen in elke kamer twee derden. -/
@[artikel "63"]
def art63_aangenomen (tweedeKamer eersteKamer : Stemming) : Bool := tweederde tweedeKamer && tweederde eersteKamer

/-- Art. 63: de regeling staat in de wet. -/
@[artikel "63"]
def art63_voorzieningen : Opdracht := ⟨.regelen, true⟩

/-! ## Art. 64: ontbinding -/

/-- Een ontbinding: de dag van het koninklijk besluit en de dag waarop de nieuwe kamer samenkomt. -/
@[artikel "64"]
structure Ontbinding where
  kamer : Kamer
  besluit : Dag
  samenkomst : Dag
  deriving DecidableEq, Repr

/-- Art. 64 lid 2: nieuwe verkiezing en samenkomst "binnen drie maanden". Interpretatiekeuze: gerekend vanaf het besluit, in
kalendermaanden. -/
@[artikel "64" 2]
def art64_lid2_tijdig (o : Ontbinding) : Bool :=
  decide (o.besluit < o.samenkomst) && decide (o.samenkomst ≤ maandenLater o.besluit 3)

/-- Art. 64 lid 3: "De ontbinding gaat in op de dag waarop de nieuw gekozen kamer samenkomt." Zit de oude kamer nog op dag
`d`? -/
@[artikel "64" 3]
def art64_lid3_oudeKamerZit (o : Ontbinding) (d : Dag) : Bool := decide (d < o.samenkomst)

/-- Er is nooit een tijd zonder kamer: op elke dag zit de oude of de nieuwe. Tussen besluit en samenkomst zit de oude nog. -/
theorem art64_lid3_geenGat (o : Ontbinding) (h : art64_lid2_tijdig o = true) :
    art64_lid3_oudeKamerZit o o.besluit = true ∧ art64_lid3_oudeKamerZit o o.samenkomst = false := by
  simp only [art64_lid2_tijdig, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [art64_lid3_oudeKamerZit, h.1]

/-- Art. 64 lid 4: mag de zittingsduur van de nieuwe kamer op `einde` aflopen? Voor de Tweede Kamer stelt de wet de termijn
vast, "niet langer [...] dan vijf jaren". De nieuwe Eerste Kamer maakt de oude termijn af. -/
@[artikel "64" 4]
def art64_lid4_eindeToegestaan (o : Ontbinding) (oudEinde einde : Dag) : Bool :=
  match o.kamer with
  | .tweede => decide (einde ≤ jarenLater o.samenkomst 5)
  | .eerste => decide (einde = oudEinde)

vereist Kieswet art "C 2" voor art64_lid4_eindeToegestaan omdat "wanneer een na ontbinding gekozen Tweede Kamer aftreedt"
vereist Kieswet art "Q 2" lid 3 voor art64_lid4_eindeToegestaan omdat "de nieuwe Eerste Kamer maakt de oude termijn af"

/-- Een reeks ontbindingen, elk met de einddag van de nieuwe kamer. `none` als een einddag niet mag. -/
@[artikel "64" 4]
def art64_reeks (oudEinde : Dag) : List (Ontbinding × Dag) → Option Dag
  | [] => some oudEinde
  | (o, einde) :: rest => if art64_lid4_eindeToegestaan o oudEinde einde then art64_reeks einde rest else none

/-- Hoe vaak de Eerste Kamer ook wordt ontbonden, haar termijn eindigt op de oorspronkelijke dag. -/
theorem art64_lid4_eersteKamerNooitLanger (reeks : List (Ontbinding × Dag)) (oudEinde einde : Dag)
    (hk : ∀ s ∈ reeks, s.1.kamer = .eerste) (h : art64_reeks oudEinde reeks = some einde) : einde = oudEinde := by
  induction reeks generalizing oudEinde with
  | nil => simpa [art64_reeks] using h.symm
  | cons s rest ih =>
    obtain ⟨o, e⟩ := s
    have ho : o.kamer = .eerste := hk (o, e) (by simp)
    simp only [art64_reeks, art64_lid4_eindeToegestaan, ho, decide_eq_true_eq] at h
    split at h
    · rename_i he
      rw [← he]
      exact ih e (fun s hs => hk s (by simp [hs])) h
    · cases h

/-- De Tweede Kamer kan door ontbinding wel langer dan vier jaren zitten, tot ten hoogste vijf. -/
example : art64_lid4_eindeToegestaan ⟨.tweede, Datum.nr ⟨2023, 9, 1⟩, Datum.nr ⟨2023, 11, 30⟩⟩ 0 (Datum.nr ⟨2028, 11, 30⟩) = true ∧
    art64_lid4_eindeToegestaan ⟨.tweede, Datum.nr ⟨2023, 9, 1⟩, Datum.nr ⟨2023, 11, 30⟩⟩ 0 (Datum.nr ⟨2028, 12, 1⟩) = false := by
  decide +kernel

end Wetgeving.Grondwet
