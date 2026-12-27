import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vormen

/-!
# Gemeentewet, hoofdstuk IVa: de rekenkamer (art. 81a–81o)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>

De onverenigbare betrekkingen (art. 81f), de eed (art. 81g) en de verboden handelingen (art. 81h) staan in `H02/Samenstelling.lean`.
De redenen voor ontslag en non-activiteit zijn gedeeld met de ombudsman (art. 81q, `H04c/Ombudsman.lean`).
-/

namespace Wetgeving.Gemeentewet

/-! ## Art. 81a–81c: instelling en benoeming -/

/-- Een rekenkamer (art. 81a–81c). -/
@[artikel "81a", artikel "81b", artikel "81c"]
structure Rekenkamer where
  /-- Art. 81b: het aantal leden stelt de raad vast. -/
  leden : Nat
  plaatsvervangers : Nat
  /-- Art. 81c lid 2: de raad benoemde een voorzitter uit de leden. -/
  voorzitter : Bool
  /-- Art. 81i lid 1: het reglement van orde regelt de werkzaamheden, en de vergaderingen. -/
  reglementWerkzaamheden : Bool
  reglementVergaderingen : Bool
  deriving DecidableEq, Repr

/-- Art. 81a–81c en 81i: is de rekenkamer goed ingericht? Een rekenkamer moet er zijn (art. 81a); heeft zij één lid, dan is een
plaatsvervanger verplicht; heeft zij er meer, dan een voorzitter en regels over vergaderen. -/
@[artikel "81a", artikel "81b", artikel "81c" 2, artikel "81c" 3, artikel "81i" 1]
def Rekenkamer.inOrde (r : Rekenkamer) : Bool :=
  decide (1 ≤ r.leden) && r.reglementWerkzaamheden &&
    (if r.leden == 1 then decide (1 ≤ r.plaatsvervangers) else r.voorzitter && r.reglementVergaderingen)

/-- Er is dus altijd meer dan één persoon beschikbaar. -/
theorem Rekenkamer.minstensTwee (r : Rekenkamer) (h : r.inOrde = true) : 2 ≤ r.leden + r.plaatsvervangers := by
  simp only [inOrde, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, _⟩, h3⟩ := h
  by_cases h' : r.leden = 1
  · simp [h'] at h3; omega
  · omega

/-- Art. 81c lid 1 en 4, 81q lid 1 en 81w lid 2: benoeming voor zes jaar. De rekenkamer kent uitdrukkelijk herbenoeming. -/
@[artikel "81c" 1, artikel "81c" 4, artikel "81q" 1, artikel "81w" 2]
def benoemingEindigt (ingang : Dag) : Dag := Kalender.jarenLater ingang 6

/-- Art. 81c lid 5: voor elke (her)benoeming overlegt de raad met de rekenkamer. -/
@[artikel "81c" 5]
def art81c_lid5_magBenoemen (overlegGevoerd : Bool) : Bool := overlegGevoerd

/-! ## Art. 81c lid 6 en 7 en 81q lid 3: ontslag -/

/-- Redenen voor ontslag van een rekenkamerlid of ombudsman. Bij een uitspraak is die onherroepelijk. -/
@[artikel "81c" 6, artikel "81c" 7, artikel "81q" 3]
inductive Ontslagreden where
  | eigenVerzoek
  /-- Aanvaarding van een onverenigbare functie of, bij de ombudsman, een ongewenste betrekking (art. 81r lid 1). -/
  | onverenigbareFunctie
  /-- Veroordeling wegens misdrijf, of een maatregel met vrijheidsbeneming. -/
  | misdrijf
  /-- Curatele, faillissement, surseance of gijzeling wegens schulden. -/
  | insolventie
  /-- De schuldsaneringsregeling natuurlijke personen. -/
  | schuldsanering
  /-- Ernstig nadeel voor het gestelde vertrouwen, naar het oordeel van de raad. -/
  | vertrouwenGeschaad
  /-- Blijvend ongeschikt door ziekte of gebreken. -/
  | blijvendOngeschikt
  /-- Handelen in strijd met art. 81h, dus art. 15. -/
  | verbodenHandeling
  deriving DecidableEq, Repr

/-- Moet of kan de raad ontslaan, of is het geen reden? -/
inductive Ontslagregel where
  | moet | kan | geenReden
  deriving DecidableEq, Repr

/-- Art. 81c lid 6 en 7: de rekenkamer. -/
@[artikel "81c" 6, artikel "81c" 7]
def Ontslagreden.rekenkamer : Ontslagreden → Ontslagregel
  | .blijvendOngeschikt | .verbodenHandeling => .kan
  | .schuldsanering => .geenReden
  | _ => .moet

/-- Art. 81q lid 3: de ombudsman. Art. 81x lid 2 en 81y lid 3: ook leden van een ombudscommissie en gezamenlijke ombudsmannen. -/
@[artikel "81q" 3, artikel "81x" 2, artikel "81y" 3]
def Ontslagreden.ombudsman : Ontslagreden → Ontslagregel
  | .verbodenHandeling => .geenReden
  | _ => .moet

/-- De verschillen: schuldsanering kost alleen de ombudsman zijn ambt, een verboden handeling alleen het rekenkamerlid, en
ongeschiktheid leidt bij de ombudsman verplicht tot ontslag. -/
theorem Ontslagreden.verschillen (r : Ontslagreden) :
    r.rekenkamer ≠ r.ombudsman ↔ r ∈ [.schuldsanering, .verbodenHandeling, .blijvendOngeschikt] := by
  cases r <;> decide

/-! ## Art. 81d: non-activiteit -/

/-- Redenen voor non-activiteit (art. 81d lid 1 en 2, 81q lid 4). Uitspraken zijn hier nog niet onherroepelijk. -/
@[artikel "81d" 1, artikel "81d" 2, artikel "81q" 4]
inductive Nonactiviteitsreden where
  | voorlopigeHechtenis | misdrijf | insolventie | schuldsanering
  /-- Lid 2: een gerechtelijk onderzoek naar een misdrijf. -/
  | gerechtelijkOnderzoek
  /-- Lid 2: een ander ernstig vermoeden van feiten die tot ontslag kunnen leiden, om deze reden. -/
  | ernstigVermoeden (van : Ontslagreden)
  deriving DecidableEq, Repr

/-- Art. 81d lid 1 en 2: de rekenkamer. Een vermoeden van een eigen verzoek of van ongeschiktheid telt niet. -/
@[artikel "81d" 1, artikel "81d" 2]
def Nonactiviteitsreden.rekenkamer : Nonactiviteitsreden → Ontslagregel
  | .voorlopigeHechtenis | .misdrijf | .insolventie => .moet
  | .schuldsanering => .geenReden
  | .gerechtelijkOnderzoek => .kan
  | .ernstigVermoeden r => if r ∈ [.eigenVerzoek, .blijvendOngeschikt, .schuldsanering] then .geenReden else .kan

/-- Art. 81q lid 4: de ombudsman. Een keuze voor de raad bij een vermoeden, zoals bij de rekenkamer, is er niet. -/
@[artikel "81q" 4]
def Nonactiviteitsreden.ombudsman : Nonactiviteitsreden → Ontslagregel
  | .voorlopigeHechtenis | .misdrijf | .insolventie | .schuldsanering => .moet
  | .gerechtelijkOnderzoek | .ernstigVermoeden _ => .geenReden

/-- Een non-activiteit van een rekenkamerlid (art. 81d lid 3). -/
@[artikel "81d" 3]
structure Nonactiviteit where
  reden : Nonactiviteitsreden
  begin_ : Dag
  /-- De dag waarop de grond verviel. -/
  grondVervallen : Option Dag := none
  /-- Verlengingen in maanden; alleen bij lid 2. -/
  verlengingen : List Nat := []
  deriving DecidableEq, Repr

/-- Art. 81d lid 3: duurt de non-activiteit op deze dag nog? Bij lid 1 zolang de grond bestaat. Bij lid 2 hoogstens zes maanden, telkens
met hoogstens drie maanden te verlengen; een langere verlenging telt voor drie. -/
@[artikel "81d" 3]
def Nonactiviteit.geldt (n : Nonactiviteit) (dag : Dag) : Bool :=
  decide (n.begin_ ≤ dag) && n.grondVervallen.all (fun d => decide (dag < d)) && match n.reden.rekenkamer with
    | .moet => true
    | .kan => decide (dag ≤ Kalender.maandenLater n.begin_ (6 + (n.verlengingen.map (min 3)).sum))
    | .geenReden => false

example : let n : Nonactiviteit := { reden := .gerechtelijkOnderzoek, begin_ := Datum.nr ⟨2024, 1, 15⟩, verlengingen := [3] }
    n.geldt (Datum.nr ⟨2024, 10, 15⟩) = true ∧ n.geldt (Datum.nr ⟨2024, 10, 16⟩) = false ∧
    { n with verlengingen := [] }.geldt (Datum.nr ⟨2024, 7, 16⟩) = false := by decide +kernel

/-! ## Art. 81e en 81i–81k: werkwijze -/

/-- Art. 81e en 81r lid 2: andere functies openbaar, op dezelfde manier als raadsleden (art. 12). -/
@[artikel "81e", artikel "81r" 2]
def functiesOpenbaar (terstond elektronisch terInzage : Bool) : Bool := art12_voldaan terstond elektronisch terInzage

/-- Art. 81i lid 2: het reglement gaat "ter kennisneming" naar de raad: die hoeft het niet goed te keuren. -/
@[artikel "81i" 2]
def art81i_lid2_geldt (vastgesteldDoorRekenkamer _raadAkkoord : Bool) : Bool := vastgesteldDoorRekenkamer

/-- Art. 81j lid 1: de middelen: van de raad, na overleg met de rekenkamer. -/
@[artikel "81j" 1]
def art81j_lid1_voldaan (overleg nodigeMiddelen : Bool) : Bool := overleg && nodigeMiddelen

/-- Waarvoor een ambtenaar van de rekenkamer daarnaast werkt (art. 81j lid 3). -/
@[artikel "81j" 3]
inductive AnderWerk where
  | geen | griffie | anderOrgaan
  deriving DecidableEq, Repr

/-- Art. 81j lid 3: alleen wie op de griffie werkt, mag ook voor de rekenkamer werken. -/
@[artikel "81j" 3]
def AnderWerk.toegestaan : AnderWerk → Bool
  | .anderOrgaan => false
  | _ => true

/-- Art. 81j lid 2: wie besluit de ambtenaar van de rekenkamer in dienst te nemen: het college, maar de raad als de voordracht iemand van
de griffie betreft. -/
@[artikel "81j" 2]
def art81j_lid2_besluit (werktOpGriffie : Bool) : Orgaan := if werktOpGriffie then .raad else .college

/-- Wie ernaast op de griffie werkt, wordt nooit door het college aangenomen: de raad gaat over zijn eigen griffie. -/
theorem AnderWerk.griffieDoorRaad (w : AnderWerk) (h : w.toegestaan = true) :
    art81j_lid2_besluit (w == .griffie) = .college ↔ w = .geen := by
  cases w <;> simp_all [art81j_lid2_besluit, toegestaan]

/-- Aan wie een ambtenaar verantwoording schuldig is. -/
inductive Verantwoordingsplaats where
  | college | rekenkamer | ombudsman
  deriving DecidableEq, Repr

/-- Art. 81j lid 2 en 4 en 81t lid 1 en 4: de arbeidsovereenkomst komt er op voordracht. Over het werk voor de rekenkamer of
ombudsman legt de ambtenaar alleen aan hen verantwoording af. -/
@[artikel "81j" 2, artikel "81j" 4, artikel "81t" 1, artikel "81t" 4]
def verantwoordingOverWerk (voorOmbudsman : Bool) : Verantwoordingsplaats := if voorOmbudsman then .ombudsman else .rekenkamer

/-- Art. 81k, 81v en 95 lid 1: vergoeding voor het werk en tegemoetkoming in de kosten staan in een verordening van de raad. -/
@[artikel "81k", artikel "81v"]
def vergoedingInVerordening (vastgesteldDoor : Orgaan) (bijVerordening : Bool) : Bool := vastgesteldDoor == .raad && bijVerordening

/-! ## Art. 81l–81o: de gemeenschappelijke rekenkamer -/

/-- Met wie de raad een gemeenschappelijke rekenkamer instelt (art. 81l). -/
@[artikel "81l"]
structure Rekenkamerdeelnemers where
  /-- Andere gemeenten. -/
  gemeenten : Nat
  provincies : Nat
  waterschappen : Nat := 0
  deriving DecidableEq, Repr

/-- De deelnemers als partijen bij een gemeenschappelijke regeling: de eigen gemeente telt mee. -/
@[artikel "81l"]
def Rekenkamerdeelnemers.alsRegeling (d : Rekenkamerdeelnemers) : WetGemeenschappelijkeRegelingen.Deelnemers :=
  { gemeenten := d.gemeenten + 1, provincies := d.provincies, waterschappen := d.waterschappen }

/-- Art. 81l: er is minstens één andere deelnemer. Dan hoeft de raad geen eigen rekenkamer in te stellen. -/
@[artikel "81l"]
def Rekenkamerdeelnemers.mogelijk (d : Rekenkamerdeelnemers) : Bool := d.alsRegeling.hoofdstuk.isSome

/-- **Eén andere gemeente, provincie of waterschap is genoeg**; alleen kan het niet. Zo volgt het uit art. 1, 51, 61 en 73 Wet gemeenschappelijke
regelingen. -/
theorem Rekenkamerdeelnemers.mogelijk_iff (d : Rekenkamerdeelnemers) : d.mogelijk = true ↔ 1 ≤ d.gemeenten + d.provincies + d.waterschappen := by
  unfold mogelijk alsRegeling WetGemeenschappelijkeRegelingen.Deelnemers.hoofdstuk
  by_cases hp : 0 < d.provincies <;> by_cases hw : 0 < d.waterschappen <;> by_cases hg : 0 < d.gemeenten <;> simp_all <;> omega

/-- Het hoofdstuk van de Wet gemeenschappelijke regelingen dat art. 81l noemt: I (via art. 1), of IV (art. 51 en 52), ook als er een waterschap meedoet. -/
@[artikel "81l"]
def Rekenkamerdeelnemers.genoemdHoofdstuk (d : Rekenkamerdeelnemers) : WetGemeenschappelijkeRegelingen.Hoofdstuk :=
  if d.provincies == 0 && d.waterschappen == 0 then .gemeenten else .gemeentenProvincies

/-- **Voor een rekenkamer samen met een waterschap noemt de wet het verkeerde hoofdstuk.** Art. 81l verwijst naar art. 51 en 52, over gemeenten en
provincies; regelingen met waterschappen staan in art. 61 en 73. -/
@[verkeerdeVerwijzing in "81l", staat WetGemeenschappelijkeRegelingen "51" en WetGemeenschappelijkeRegelingen "52", bedoeld WetGemeenschappelijkeRegelingen "61" en WetGemeenschappelijkeRegelingen "73"]
theorem art81l_waterschap (g p : Nat) (w : Nat) (hw : 0 < w) :
    (Rekenkamerdeelnemers.mk g p w).alsRegeling.hoofdstuk ≠ some (Rekenkamerdeelnemers.mk g p w).genoemdHoofdstuk ∧
      (Rekenkamerdeelnemers.mk 1 0 0).alsRegeling.hoofdstuk = some (Rekenkamerdeelnemers.mk 1 0 0).genoemdHoofdstuk ∧
      (Rekenkamerdeelnemers.mk 0 1 0).alsRegeling.hoofdstuk = some (Rekenkamerdeelnemers.mk 0 1 0).genoemdHoofdstuk := by
  refine ⟨?_, by decide, by decide⟩
  have hw' : w ≠ 0 := by omega
  by_cases hp : 0 < p <;> simp [Rekenkamerdeelnemers.alsRegeling, Rekenkamerdeelnemers.genoemdHoofdstuk, WetGemeenschappelijkeRegelingen.Deelnemers.hoofdstuk, hp, hw, hw']

/-- Art. 81l: de artikelen van de Wet gemeenschappelijke regelingen die niet gelden, met de leden. Een lege lijst is het hele artikel. -/
@[artikel "81l"]
def art81l_nietVanToepassing : List (String × List Nat) :=
  [("10", [2, 3, 5, 6, 7, 8]), ("10a", []), ("11", []), ("11a", []), ("15", []), ("16", []), ("17", []), ("20", [3]), ("21", []),
    ("22", []), ("23", []), ("30", []), ("54", [])]

/-- Welke artikelen van paragraaf 1 voor de gemeenschappelijke rekenkamer gelden (art. 81m lid 1 en 2). `none`: het hele artikel;
`some l`: alleen die leden. -/
@[artikel "81m" 1, artikel "81m" 2]
def art81m_vanToepassing : List (String × Option (List Nat)) :=
  [("81b", none), ("81c", none), ("81d", none), ("81e", none), ("81f", none), ("81g", none), ("81h", none), ("81i", none),
    ("81j", some [1, 3, 4])]

/-- Art. 81m en 81o: wat voor de gewone rekenkamer in de wet staat en voor de gemeenschappelijke niet (personeel aannemen en
vergoeding), moet in de regeling staan. -/
@[artikel "81o"]
def art81o_inRegeling : List String := ["81j lid 2", "81k"]

theorem art81o_vultAan : ("81k", none) ∉ art81m_vanToepassing ∧ ("81j", some [1, 3, 4]) ∈ art81m_vanToepassing := by decide

/-- Art. 81n: is de betrekking onverenigbaar met een rekenkamer van gemeenten samen met provincies of waterschappen? Dit komt boven op
art. 81f. Onder a en b noemen de deelnemende provincie en het deelnemende waterschap. Onder c en d noemen dat niet; letterlijk gelden zij
dus voor provincie en waterschap, ook als maar een van beide meedoet. -/
@[artikel "81n", artikel "81m" 1]
def art81n_onverenigbaar (metProvincies metWaterschappen : Bool) (b : Betrekking) : Bool :=
  onverenigbaar .rekenkamerlid b || (metProvincies && b ∈ [.lidProvincialeStaten, .ambtenaarProvincie]) ||
    (metWaterschappen && b ∈ [.lidWaterschapsbestuur, .ambtenaarWaterschap]) ||
    ((metProvincies || metWaterschappen) && b ∈ [.ambtenaarToezichtProvincie, .wettelijkAdviseurProvincie,
      .ambtenaarToezichtWaterschap, .wettelijkAdviseurWaterschap])

/-- Een lid van provinciale staten mag in de rekenkamer van een gemeente, maar niet in die van gemeente en provincie samen. -/
example : art81n_onverenigbaar false false .lidProvincialeStaten = false ∧
    art81n_onverenigbaar true false .lidProvincialeStaten = true := by decide

/-- Zonder provincie of waterschap voegt art. 81n niets toe aan art. 81f. -/
theorem art81n_alleenGemeenten (b : Betrekking) : art81n_onverenigbaar false false b = onverenigbaar .rekenkamerlid b := by
  simp [art81n_onverenigbaar]

end Wetgeving.Gemeentewet
