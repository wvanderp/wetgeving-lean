import Wetgeving.Rijk.Kieswet.HE.Stembureaus
import Wetgeving.Rijk.Kieswet.HV.Opvolging

/-!
# Kieswet, hoofdstuk A § 2 en § 3: de Kiesraad en de kwaliteit van het verkiezingsproces

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). Paragraaf 3 en de meeste andere regels gelden sinds
1 januari 2026 (Wet kwaliteitsbevordering uitvoering verkiezingsproces, Stb. 2025, 270).

De Kiesraad stelt bij drie verkiezingen de uitslag vast en houdt sinds 2026 ook toezicht op het verloop, bij alle verkiezingen. Bij die drie
moeten het andere mensen zijn (art. A 3 lid 3). Zijn aanwijzingen over de uitslagprogrammatuur staan in `HE/Uitslagprogrammatuur.lean`.

Of er een risico is en of een aanwijzing evenredig is, zijn oordelen en dus invoer. De Kaderwet adviescolleges en de Kaderwet
zelfstandige bestuursorganen staan nog niet in Lean.
-/

namespace Wetgeving.Kieswet

/-! ## § 2. Samenstelling en taken -/

/-- Art. A 2: er is een Kiesraad, gevestigd te 's-Gravenhage. -/
@[artikel "A 2"]
def art_A2_vestigingsplaats : String := "'s-Gravenhage"

/-- Art. A 3 lid 1: de taken van de Kiesraad. -/
@[artikel "A 3" 1]
inductive Kiesraadstaak where
  | a_centraalStembureau
  | b_advies
  /-- Zorg voor de programmatuur (hoofdstuk Ea). -/
  | c_programmatuur
  /-- De kwaliteit van de uitvoering bevorderen (§ 3). -/
  | d_kwaliteit
  | e_uitslagenVerzamelen
  | f_overige
  deriving DecidableEq, Repr

/-- De plaatsen in de Kiesraad. Een ondervoorzitter is een van de zes andere leden (art. A 5 lid 1). -/
@[artikel "A 5" 1, artikel "A 5" 2]
inductive Kiesraadsrol where
  | voorzitter | ondervoorzitter | lid | buitengewoonLid
  deriving DecidableEq, Repr

/-- Art. A 5 lid 1: een voorzitter, zes andere leden en twee buitengewone leden. -/
@[artikel "A 5" 1]
def art_A5_lid1_volledig (leden : List Kiesraadsrol) : Bool :=
  leden.count .voorzitter == 1 && leden.count .ondervoorzitter + leden.count .lid == 6 && leden.count .buitengewoonLid == 2

/-- Een lid van de Kiesraad, met de taken waarvoor hij is aangewezen. -/
@[artikel "A 3" 2, artikel "A 3" 3]
structure Kiesraadslid where
  rol : Kiesraadsrol
  /-- Lid 2: aangewezen voor het werk als centraal stembureau. -/
  aangewezenCentraalStembureau : Bool := false
  /-- Lid 3: aangewezen voor toezicht en aanwijzingen. -/
  aangewezenToezicht : Bool := false
  deriving DecidableEq, Repr

/-- Art. A 3 lid 2: wie als centraal stembureau optreedt: de voorzitter, de buitengewone leden en de aangewezen leden. -/
@[artikel "A 3" 2]
def art_A3_lid2_steltUitslagVast (l : Kiesraadslid) : Bool :=
  l.rol == .voorzitter || l.rol == .buitengewoonLid || l.aangewezenCentraalStembureau

/-- Art. A 3 lid 3 en A 5 lid 2: wie bij deze verkiezing toezicht houdt en aanwijzingen geeft (art. A 12, A 13, Ea 10–Ea 12). Is de Kiesraad
zelf centraal stembureau, dan een ondervoorzitter en aangewezen leden die niet aan de uitslag meewerken. Bij andere verkiezingen ieder lid
dat niet buitengewoon is. -/
@[artikel "A 3" 3, artikel "A 5" 2]
def art_A3_lid3_houdtToezicht (orgaan : Vertegenwoordiging) (l : Kiesraadslid) : Bool :=
  if art_E15_centraalStembureau orgaan == .kiesraad then
    (l.rol == .ondervoorzitter || (l.rol == .lid && l.aangewezenToezicht)) && !art_A3_lid2_steltUitslagVast l
  else l.rol != .buitengewoonLid

/-- **Bij de Tweede Kamer, de Eerste Kamer en het Europees Parlement keurt niemand zijn eigen werk**: wie de uitslag vaststelt, houdt geen
toezicht. Bij een raadsverkiezing mag de voorzitter allebei, want dan stelt de Kiesraad de uitslag niet vast. -/
theorem art_A3_gescheiden (orgaan : Vertegenwoordiging) (l : Kiesraadslid) (h : art_E15_centraalStembureau orgaan = .kiesraad) :
    (art_A3_lid2_steltUitslagVast l && art_A3_lid3_houdtToezicht orgaan l) = false ∧
      art_A3_lid3_houdtToezicht .gemeenteraad { rol := .voorzitter } = true := by
  refine ⟨?_, by decide⟩
  simp only [art_A3_lid3_houdtToezicht, h, beq_self_eq_true, ite_true]
  cases art_A3_lid2_steltUitslagVast l <;> simp

/-- Een buitengewoon lid doet alleen mee aan de uitslag, bij geen enkele verkiezing aan het toezicht. -/
theorem art_A5_lid2_buitengewoon (orgaan : Vertegenwoordiging) (l : Kiesraadslid) (h : l.rol = .buitengewoonLid) :
    art_A3_lid2_steltUitslagVast l = true ∧ art_A3_lid3_houdtToezicht orgaan l = false := by
  simp [art_A3_lid2_steltUitslagVast, art_A3_lid3_houdtToezicht, h]

/-- **De Kiesraad telt negen mensen, maar kan volledig zijn zonder ondervoorzitter.** Art. A 5 lid 1 zegt dat de Raad ondervoorzitters "kan"
aanwijzen; art. A 3 lid 3 heeft er bij een Kamerverkiezing een nodig. -/
theorem art_A5_ondervoorzitterNietVerplicht :
    let zonder := .voorzitter :: List.replicate 6 .lid ++ List.replicate 2 .buitengewoonLid
    zonder.length = 9 ∧ art_A5_lid1_volledig zonder = true ∧ zonder.contains .ondervoorzitter = false := by decide

/-- Art. A 5 lid 5: hoe een lid of buitengewoon lid van de Kiesraad vertrekt. -/
@[artikel "A 5" 5]
inductive OntslagKiesraad where
  /-- Eerste zin: op eigen aanvraag. -/
  | eigenAanvraag
  /-- Tweede zin: ongeschiktheid, onbekwaamheid of andere zwaarwegende redenen in de persoon. -/
  | wegensDePersoon
  deriving DecidableEq, Repr

/-- Art. A 5 lid 5: de minister ontslaat op aanvraag. Voor ontslag wegens de persoon is een koninklijk
besluit nodig, en de voordracht volgt pas nadat de Kiesraad is gehoord. -/
@[artikel "A 5" 5]
def art_A5_lid5_ontslagMogelijk (o : OntslagKiesraad) (aanvraag bijKoninklijkBesluit
    kiesraadGehoord : Bool) : Bool :=
  match o with
  | .eigenAanvraag => aanvraag
  | .wegensDePersoon => bijKoninklijkBesluit && kiesraadGehoord

/-- **De minister kan een lid niet zelf wegsturen**: zonder aanvraag van het lid is er een koninklijk besluit nodig, en de Kiesraad moet zijn
gehoord. -/
theorem art_A5_lid5_nietDeMinisterAlleen (o : OntslagKiesraad) (kb gehoord : Bool)
    (h : art_A5_lid5_ontslagMogelijk o false kb gehoord = true) : kb = true ∧ gehoord = true := by
  cases o <;> simp_all [art_A5_lid5_ontslagMogelijk]

/-- Art. A 4: de artikelen van de Kaderwet zelfstandige bestuursorganen die niet gelden. -/
@[artikel "A 4"]
def art_A4_uitgezonderd : List Nat := [12, 21, 22]

/-- Art. A 6 lid 2: de artikelen van de Kaderwet adviescolleges die niet gelden. -/
@[artikel "A 6" 2]
def art_A6_lid2_uitgezonderd : List Nat := [21, 29]

/-- Art. A 5 lid 3 en 4 en A 6 lid 1: de artikelen van de Kaderwet adviescolleges die de Kieswet uitdrukkelijk van toepassing verklaart: 11,
12 (lid 3) en 16. Art. 15 staat er sinds 2026 niet meer bij; de secretaris staat nu in art. A 8. -/
@[artikel "A 5" 3, artikel "A 5" 4, artikel "A 6" 1]
def art_A6_vanToepassing : List Nat := [11, 12, 16]

/-- De artikelen waarop de Kieswet voortbouwt, zijn niet uitgezonderd: goedkeuring van het bestuursreglement (art. 11) en inlichtingen aan de
minister (art. 20) uit de Kaderwet zelfstandige bestuursorganen. Beleidsregels geven (21) en besluiten vernietigen (22) kan de minister
bij de Kiesraad niet. -/
theorem art_A4_A6_sluitAan :
    [11, 20].all (!art_A4_uitgezonderd.contains ·) = true ∧ [21, 22].all (art_A4_uitgezonderd.contains ·) = true ∧
      art_A6_vanToepassing.all (!art_A6_lid2_uitgezonderd.contains ·) = true := by decide

/-- Art. A 7: het bestuursreglement komt pas in de Staatscourant als de minister het heeft goedgekeurd. -/
@[artikel "A 7"]
def art_A7_bekendmaken (vastgesteld goedgekeurd : Bool) : Bool := vastgesteld && goedgekeurd

vereist KaderwetZelfstandigeBestuursorganen art "11" lid 1 voor art_A7_bekendmaken omdat "goedkeuring van het bestuursreglement"

/-- Wie de Staat vertegenwoordigt bij een overeenkomst. -/
inductive VertegenwoordigerStaat where
  | voorzitterKiesraad
  /-- De Kiesraad zelf, als college van de Comptabiliteitswet 2016. -/
  | kiesraad
  | minister
  deriving DecidableEq, Repr

/-- Art. A 8 lid 3: voor de arbeidsovereenkomst met de secretaris en de medewerkers tekent de voorzitter. Voor het overige blijft art. 4.6 Comptabiliteitswet 2016 gelden: de Kiesraad is
een college in de zin van die wet en handelt voor zijn eigen taak zelf (lid 2), daarbuiten de minister (lid 1). -/
@[artikel "A 8" 3]
def art_A8_lid3_vertegenwoordiger (individueleArbeidsovereenkomstBureau voorTaakKiesraad : Bool) : VertegenwoordigerStaat :=
  if individueleArbeidsovereenkomstBureau then .voorzitterKiesraad else if voorTaakKiesraad then .kiesraad else .minister

vereist Comptabiliteitswet2016 art "4.6" lid 1 voor art_A8_lid3_vertegenwoordiger omdat "wie de Staat vertegenwoordigt bij privaatrechtelijke rechtshandelingen"

/-- Art. A 7 en A 8: van de minister heeft de Kiesraad nog de goedkeuring van zijn reglement nodig, niet meer zijn handtekening om personeel
aan te nemen. -/
theorem art_A7_A8_zelfstandigheid (v t : Bool) :
    art_A7_bekendmaken v false = false ∧ art_A8_lid3_vertegenwoordiger true t = .voorzitterKiesraad := by simp [art_A7_bekendmaken, art_A8_lid3_vertegenwoordiger]

/-- Art. A 8 lid 2 en A 9 lid 2: wie voor de Kiesraad werkt zonder er lid van te zijn. -/
@[artikel "A 8" 1, artikel "A 8" 2, artikel "A 9" 1]
inductive Kiesraadmedewerker where
  | secretaris | medewerkerBureau
  /-- Art. A 9: aangewezen om namens de Kiesraad ondersteuning te geven. -/
  | aangewezenPersoon
  deriving DecidableEq, Repr

/-- Art. A 9 lid 2: kan deze persoon worden aangewezen om de stembureaus namens de Kiesraad te ondersteunen? Voldoende kennis en een
onverenigbare functie in het verkiezingsproces zijn oordelen. -/
@[artikel "A 9" 2]
def art_A9_lid2_aanwijsbaar (p : Bureaukandidaat) (aanwijzing stemming : Datum) (lidKiesraad onverenigbareFunctie : Bool) : Bool :=
  !lidKiesraad && !onverenigbareFunctie && Datum.leeftijdBereikt p.geboren stemming 18 && !ontzetVanKiesrecht p.ontzettingen aanwijzing &&
    !p.lidVanOrgaan && !(p.kandidaat || p.kandidaatInDezeKring) && p.trainingGevolgdEnKundig

/-- **De Kiesraad mag minder mensen aanwijzen dan een gemeente in het stembureau kan benoemen.** Wie in een andere kieskring kandidaat is, kan
in het stembureau (art. E 4), maar niet namens de Kiesraad langs de stembureaus. -/
theorem art_A9_strengerDanE4 (p : Bureaukandidaat) (a s : Datum) (l o : Bool) (h : p.kandidaat = true) :
    art_A9_lid2_aanwijsbaar p a s l o = false ∧
      art_E4_benoembaar .stembureau { geboren := ⟨1980, 1, 1⟩, kandidaat := true } ⟨⟨2026, 2, 2⟩, ⟨2026, 3, 18⟩⟩ = true := by
  exact ⟨by simp [art_A9_lid2_aanwijsbaar, h], by decide⟩

/-- **De peildag van de ontzetting verschilt.** Voor het stembureau telt de dag van de kandidaatstelling, voor de Kiesraad de dag van
aanwijzing. Wiens ontzetting er net tussenin afloopt, kan alleen nog door de Kiesraad worden aangewezen. -/
theorem art_A9_andereDagDanE4 :
    let p : Bureaukandidaat := { geboren := ⟨1980, 1, 1⟩, ontzettingen := [
      { ontzetting := { recht := .kiesrecht, bijDeWetGenoemd := true, gevangenisstraf := none }
        onherroepelijkOp := some (Datum.nr ⟨2023, 2, 20⟩), duur := some (WetboekVanStrafrecht.maand 36) }] }
    art_E4_benoembaar .stembureau p ⟨⟨2026, 2, 2⟩, ⟨2026, 3, 18⟩⟩ = false ∧
      art_A9_lid2_aanwijsbaar p ⟨2026, 3, 2⟩ ⟨2026, 3, 18⟩ false false = true := by decide

/-! ## § 3. Ondersteuning en regels bij onvoorziene omstandigheden (art. A 10 en A 11) -/

/-- Art. A 11 lid 1 en A 10: wie de Kiesraad ondersteunt. "Stembureau" is hier elk bureau, van stembureau tot centraal stembureau. -/
@[artikel "A 10", artikel "A 11" 1]
inductive Ondersteunde where
  | burgemeester | college | dagelijksBestuurWaterschap
  | bureau (b : Bureau)
  deriving DecidableEq, Repr

/-- Een regel van de Kiesraad over hoe de bureaus in onvoorziene omstandigheden handelen (art. A 11 lid 4). -/
@[artikel "A 11" 4]
structure Noodregel where
  onvoorzieneOmstandigheden : Bool
  tijdensUitvoering : Bool
  goedgekeurdDoorMinister : Bool
  /-- De dag waarop de regel vervalt, vastgesteld bij de regel zelf. -/
  vervaltOp : Option Dag
  deriving DecidableEq, Repr

/-- Art. A 11 lid 4: geldt zo'n regel op `dag`? -/
@[artikel "A 11" 4]
def Noodregel.geldt (r : Noodregel) (dag : Dag) : Bool :=
  r.onvoorzieneOmstandigheden && r.tijdensUitvoering && r.goedgekeurdDoorMinister && r.vervaltOp.any (decide <| dag < ·)

/-- **Een noodregel van de Kiesraad geldt nooit voor altijd en nooit zonder de minister.** De instructies en kwaliteitsstandaarden van lid 3
vragen geen goedkeuring, maar binden ook niet. -/
theorem art_A11_lid4_tijdelijk (r : Noodregel) :
    (r.vervaltOp = none → ∀ d, r.geldt d = false) ∧ (r.goedgekeurdDoorMinister = false → ∀ d, r.geldt d = false) ∧
      (∀ e d, r.vervaltOp = some e → e ≤ d → r.geldt d = false) := by
  refine ⟨fun h d => by simp [Noodregel.geldt, h], fun h d => by simp [Noodregel.geldt, h], fun e d h hd => ?_⟩
  have : ¬ d < e := Nat.not_lt.mpr hd
  simp [Noodregel.geldt, h, this]

/-! ## Art. A 12: de procesaanwijzing -/

/-- Hoe groot het risico is voor het verloop van de verkiezing of de betrouwbaarheid van de uitslag. -/
@[artikel "A 12" 1, artikel "A 16"]
inductive Risico where
  | geen | aanwezig | ernstig
  deriving DecidableEq, Repr

/-- Een onregelmatigheid die de Kiesraad ziet. -/
@[artikel "A 12" 1, artikel "A 13" 1]
structure Onregelmatigheid where
  /-- Over de feitelijke gang van zaken op een plaats die een bureau gebruikt. -/
  feitelijkeGangVanZaken : Bool := true
  risico : Risico
  /-- Overleg heeft de onregelmatigheid en het gevaar niet weggenomen. -/
  overlegHielpNiet : Bool := false
  deriving DecidableEq, Repr

/-- Waar in de wet een bureau zijn uitkomst vaststelt. -/
@[artikel "N 6", artikel "N 25", artikel "Na 18", artikel "Na 26", artikel "O 5", artikel "O 16", artikel "P 20"]
def Bureau.vaststelling : Bureau → List String
  | .stembureau => ["N 6"]
  | .briefstembureau => ["N 25"]
  | .gemeentelijk => ["Na 18", "Na 26"]
  | .hoofd => ["O 5"]
  | .nationaalBrief => ["O 16"]
  | .centraal => ["P 20"]

/-- Art. A 12 lid 2 onder b: de vaststellingen waarover een procesaanwijzing niet kan gaan. T 10 is die in de statenvergadering. -/
@[artikel "A 12" 2]
def art_A12_lid2_b_uitkomsten : List String := ["N 6", "N 25", "Na 18", "Na 26", "O 5", "P 20", "T 10"]

/-- Waarop een procesaanwijzing betrekking heeft. -/
@[artikel "A 12" 2]
inductive Aanwijzingsonderwerp where
  | gangVanZaken
  /-- Lid 2 onder a: een taak van burgemeester, college of dagelijks bestuur. -/
  | gemeentelijkeTaak
  /-- Lid 2 onder b: de uitkomst die een bureau volgens dit artikel vaststelt. -/
  | uitkomst (artikel : String)
  deriving DecidableEq, Repr

/-- Art. A 12 lid 2: is dit onderwerp uitgesloten? -/
@[artikel "A 12" 2]
def Aanwijzingsonderwerp.uitgesloten : Aanwijzingsonderwerp → Bool
  | .gangVanZaken => false
  | .gemeentelijkeTaak => true
  | .uitkomst a => art_A12_lid2_b_uitkomsten.contains a

/-- Een aanwijzing van de Kiesraad aan een bureau of zijn voorzitter. -/
@[artikel "A 12"]
structure Procesaanwijzing where
  aanleiding : Onregelmatigheid
  onderwerp : Aanwijzingsonderwerp
  /-- Lid 3. -/
  evenredig : Bool
  /-- Lid 4: de uiterste dag om eraan te voldoen. -/
  termijn : Option Dag
  deriving DecidableEq, Repr

/-- Art. A 12 lid 1–4: mag de Kiesraad deze aanwijzing geven? -/
@[artikel "A 12" 1, artikel "A 12" 2, artikel "A 12" 3, artikel "A 12" 4]
def Procesaanwijzing.toegestaan (p : Procesaanwijzing) : Bool :=
  p.aanleiding.feitelijkeGangVanZaken && p.aanleiding.risico != .geen && p.aanleiding.overlegHielpNiet && !p.onderwerp.uitgesloten &&
    p.evenredig && p.termijn.isSome

/-- **De Kiesraad praat eerst, en komt niet aan de telling.** Zonder vergeefs overleg is er geen aanwijzing, en de uitkomst van een stembureau
blijft van dat bureau. -/
theorem art_A12_grenzen (p : Procesaanwijzing) (h : p.toegestaan = true) :
    p.aanleiding.overlegHielpNiet = true ∧ p.onderwerp ≠ .uitkomst "N 6" ∧ p.onderwerp ≠ .gemeentelijkeTaak := by
  simp only [Procesaanwijzing.toegestaan, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1.1.2, ?_, ?_⟩ <;> intro hx <;> rw [hx] at h <;> exact absurd h.1.1.2 (by decide)

/-- **De uitkomst van het nationaal briefstembureau staat niet op de lijst.** Van elk ander bureau noemt art. A 12 lid 2 onder b de artikelen
waarin het zijn uitkomst vaststelt; art. O 16 ontbreekt, hoewel art. A 10 dat bureau wel meetelt. -/
theorem art_A12_O16_ontbreekt (b : Bureau) :
    b.vaststelling.all (art_A12_lid2_b_uitkomsten.contains ·) = (b != .nationaalBrief) := by cases b <;> decide

/-! ## Art. A 13–A 16: rapport, oordeel en inlichtingen -/

/-- Art. A 13 lid 1: elke vastgestelde onregelmatigheid in de feitelijke gang van zaken komt in de rapportage, en elke aanwijzing. -/
@[artikel "A 13" 1]
def art_A13_inRapportage (o : Onregelmatigheid) (procesaanwijzingGegeven : Bool) : Bool :=
  o.feitelijkeGangVanZaken || procesaanwijzingGegeven

/-- Art. A 16: een onregelmatigheid met ernstige risico's meldt de Kiesraad uit zichzelf aan de minister. -/
@[artikel "A 16"]
def art_A16_meldenAanMinister (o : Onregelmatigheid) : Bool := o.risico == .ernstig

vereist KaderwetZelfstandigeBestuursorganen art "20" voor art_A16_meldenAanMinister omdat "onverminderd: inlichtingen op verzoek van de minister"

/-- **De drempels lopen op.** Elke onregelmatigheid staat in het openbare rapport, ook zonder risico; een aanwijzing vraagt een risico en
vergeefs overleg; de minister hoort het pas uit zichzelf als het risico ernstig is, maar dan zonder dat overleg nodig is. -/
theorem art_A12_A13_A16_trap (p : Procesaanwijzing) (h : p.toegestaan = true) :
    art_A13_inRapportage p.aanleiding true = true ∧ art_A13_inRapportage { risico := .geen } false = true ∧
      art_A16_meldenAanMinister { risico := .aanwezig, overlegHielpNiet := true } = false ∧
      art_A16_meldenAanMinister { risico := .ernstig } = true ∧ p.aanleiding.risico ≠ .geen := by
  refine ⟨by simp [art_A13_inRapportage], by decide, by decide, by decide, ?_⟩
  intro hr; simp [Procesaanwijzing.toegestaan, hr] at h

/-- Art. A 15: welke bureaus de Kiesraad inlichtingen geven, gevraagd en uit eigen beweging. Ook burgemeester, college en dagelijks bestuur
moeten dat. -/
@[artikel "A 15"]
def art_A15_inlichtingenplicht : Ondersteunde → Bool
  | .bureau .stembureau | .bureau .briefstembureau => false
  | _ => true

/-- **Het gewone stembureau en het briefstembureau hoeven de Kiesraad niets te vertellen.** Zij kunnen wel een procesaanwijzing krijgen (art.
A 10 en A 12). Hun informatie moet dus via de burgemeester of het gemeentelijk stembureau komen. -/
theorem art_A15_zonderStembureau (o : Ondersteunde) :
    art_A15_inlichtingenplicht o = false ↔ o = .bureau .stembureau ∨ o = .bureau .briefstembureau := by
  cases o with
  | bureau b => cases b <;> decide
  | _ => decide

/-- Art. A 14 lid 1: het oordeel dat een nieuwe stemming nodig is, moet er zijn voordat het orgaan de geloofsbrieven onderzoekt (art. V 4). De
tijdstippen zijn in minuten. -/
@[artikel "A 14" 1]
def art_A14_tijdig (kenbaarGemaakt aanvangOnderzoek : Nat) : Bool := decide (kenbaarGemaakt < aanvangOnderzoek)

/-- Art. A 14 lid 1 met V 4 en V 6: wie beslist over een nieuwe stemming. Het oordeel van de Kiesraad is er een voor het orgaan om te wegen;
`besluitOrgaan` is wat het orgaan zelf besluit. -/
@[artikel "A 14" 1, artikel "V 6" 2]
def art_A14_nieuweStemming (_oordeelKiesraad : Option Bool) (besluitOrgaan : Bool) : Bool := besluitOrgaan

/-- **De Kiesraad adviseert, de volksvertegenwoordiging beslist.** Zijn oordeel verandert de uitkomst niet vanzelf. Bij een tussentijdse
benoeming heeft het geen plaats meer: dan onderzoekt het orgaan het verloop van de stemming niet (art. V 4 lid 3). -/
theorem art_A14_nietBindend (o : Option Bool) (b : Bool) :
    art_A14_nieuweStemming o b = art_A14_nieuweStemming none b ∧ art_V4_onderzoekt true .verloopOfUitslagVerkiezing = false ∧
      art_V4_onderzoekt false .verloopOfUitslagVerkiezing = true := ⟨rfl, rfl, rfl⟩

/-- Op de minuut dat het onderzoek begint, is het te laat. -/
theorem art_A14_teLaat (t : Nat) : art_A14_tijdig t t = false ∧ art_A14_tijdig t (t + 1) = true := by simp [art_A14_tijdig]

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- Van de Kaderwet adviescolleges vallen art. 21 en 29 weg, en blijven art. 11, 12 en 16 uitdrukkelijk gelden. Uit de Kaderwet zelfstandige bestuursorganen vallen drie andere
artikelen weg; alleen nummer 21 komt in beide rijen voor, en dat zijn verschillende artikelen. -/
theorem kaderwetten_uitgezonderd (n : Nat) : (art_A6_lid2_uitgezonderd.contains n && art_A4_uitgezonderd.contains n) = true ↔ n = 21 := by
  simp [art_A6_lid2_uitgezonderd, art_A4_uitgezonderd]; omega

theorem art_A6_perArtikel : (List.range 32).filter art_A6_lid2_uitgezonderd.contains = [21, 29] ∧ (List.range 32).filter art_A6_vanToepassing.contains = [11, 12, 16] := by decide

/-- **De Kiesraad mag zeggen hoe het moet, niet wat eruit komt.** Van alle onderwerpen is alleen de gang van zaken, en een uitkomst die niet in de lijst staat, open. -/
theorem art_A12_openOnderwerp : Aanwijzingsonderwerp.gangVanZaken.uitgesloten = false ∧ Aanwijzingsonderwerp.gemeentelijkeTaak.uitgesloten = true ∧
    (Aanwijzingsonderwerp.uitkomst "P 20").uitgesloten = true := by decide

/-- **Een ondervoorzitter stelt geen uitslag vast**, een gewoon lid alleen als het daarvoor is aangewezen; de voorzitter en de buitengewone leden altijd. -/
theorem art_A3_wieUitslag (a t : Bool) : art_A3_lid2_steltUitslagVast ⟨.voorzitter, a, t⟩ = true ∧ art_A3_lid2_steltUitslagVast ⟨.buitengewoonLid, a, t⟩ = true ∧
    art_A3_lid2_steltUitslagVast ⟨.lid, a, t⟩ = a ∧ art_A3_lid2_steltUitslagVast ⟨.ondervoorzitter, false, t⟩ = false := by cases a <;> cases t <;> decide

/-- **Toezicht vraagt een aanwijzing, behalve voor de ondervoorzitter**, en wie de uitslag vaststelt, houdt geen toezicht. Dit geldt bij de verkiezingen waar de Kiesraad zelf centraal stembureau is. -/
theorem art_A3_wieToezicht (c t : Bool) : art_A3_lid3_houdtToezicht .tweedeKamer ⟨.lid, c, t⟩ = (t && !c) ∧ art_A3_lid3_houdtToezicht .tweedeKamer ⟨.ondervoorzitter, c, t⟩ = !c ∧
    art_A3_lid3_houdtToezicht .tweedeKamer ⟨.voorzitter, c, t⟩ = false := by cases c <;> cases t <;> decide

end Wetgeving.Kieswet
