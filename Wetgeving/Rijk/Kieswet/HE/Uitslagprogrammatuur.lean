import Wetgeving.Rijk.Kieswet.HA.Kiesraad

/-!
# Kieswet, hoofdstuk Ea: de programmatuur waarmee de uitslag wordt berekend

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). Het hoofdstuk geldt sinds 1 augustus 2025 (Wet programmatuur
verkiezingsuitslagen, Stb. 2024, 92), met art. Q 7 voor de Eerste Kamer en art. Ya 3b voor Caribisch Nederland. Hoe de bureaus de
programmatuur vullen en controleren, staat in `HN/Programmatuur.lean`.

Eén programma, drie rollen:

* de **Kiesraad** maakt het, laat het toetsen en stelt het beschikbaar (art. Ea 2–Ea 5);
* de **voorziener**, meestal burgemeester en wethouders, zorgt voor veilige apparatuur (art. Ea 6);
* de **gebruiker**, een stembureau dat uitkomsten optelt, moet ermee werken (art. Ea 7).

Of iets veilig, betrouwbaar of ondergeschikt is, is een oordeel en dus invoer. De voorschriften van de Kiesraad en de algemene maatregel van
bestuur ontbreken.
-/

namespace Wetgeving.Kieswet

/-! ## Art. Ea 1 en Ea 7: wie de programmatuur gebruikt -/

/-- Art. Ea 1: de gebruikers. -/
@[artikel "Ea 1"]
inductive Gebruiker where
  | gemeentelijk | hoofd | nationaalBrief | centraal
  deriving DecidableEq, Repr

/-- Welk bureau de gebruiker is. -/
@[artikel "Ea 1"]
def Gebruiker.bureau : Gebruiker → Bureau
  | .gemeentelijk => .gemeentelijk
  | .hoofd => .hoofd
  | .nationaalBrief => .nationaalBrief
  | .centraal => .centraal

/-- Art. Ea 1, Ea 7 lid 1 en Q 7 lid 2: de vaststelling waarvoor het bureau de programmatuur gebruikt. Bij de Eerste Kamer is er alleen een
centraal stembureau, en is het art. U 3. -/
@[artikel "Ea 1", artikel "Ea 7" 1, artikel "Q 7" 2]
def Gebruiker.vaststelling (orgaan : Vertegenwoordiging) : Gebruiker → String
  | .gemeentelijk => "Na 26"
  | .hoofd => "O 5"
  | .nationaalBrief => "O 16"
  | .centraal => if orgaan == .eersteKamer then "U 3" else "P 20"

/-- **In het stemlokaal komt er geen programma aan te pas.** Het stembureau en het briefstembureau tellen zonder; alle bureaus die uitkomsten
optellen, gebruiken het voor precies de aantallen die de wet hen laat vaststellen. -/
theorem art_Ea1_alleenOptellers (b : Bureau) :
    ((∃ g : Gebruiker, g.bureau = b) ↔ b ≠ .stembureau ∧ b ≠ .briefstembureau) ∧
      ∀ g : Gebruiker, g.bureau.vaststelling.contains (g.vaststelling .tweedeKamer) = true := by
  constructor
  · constructor
    · rintro ⟨g, rfl⟩; cases g <;> decide
    · intro h
      cases b with
      | stembureau => exact absurd rfl h.1
      | briefstembureau => exact absurd rfl h.2
      | gemeentelijk => exact ⟨.gemeentelijk, rfl⟩
      | hoofd => exact ⟨.hoofd, rfl⟩
      | nationaalBrief => exact ⟨.nationaalBrief, rfl⟩
      | centraal => exact ⟨.centraal, rfl⟩
  · intro g; cases g <;> decide

/-- Welke burgemeester en wethouders art. Ea 1 bij de gebruiker noemt. -/
@[artikel "Ea 1"]
inductive CollegeEa1 where
  /-- Het college dat het gemeentelijk stembureau instelde. -/
  | insteller
  /-- 's-Gravenhage, voor het nationaal briefstembureau. -/
  | denHaag
  /-- De gemeente waar het centraal stembureau voor raad of staten zit. -/
  | zetelCentraalStembureau
  deriving DecidableEq, Repr

/-- Art. Ea 1, de omschrijving van "burgemeester en wethouders". -/
@[artikel "Ea 1"]
def art_Ea1_college : Gebruiker → Option CollegeEa1
  | .gemeentelijk => some .insteller
  | .nationaalBrief => some .denHaag
  | .centraal => some .zetelCentraalStembureau
  | .hoofd => none

/-- **Voor het hoofdstembureau wijst art. Ea 1 geen college aan.** Het hoofdstembureau is wel gebruiker, en art. Ea 6 laat "burgemeester en
wethouders" hem in staat stellen de programmatuur te gebruiken. -/
theorem art_Ea1_hoofdstembureauOntbreekt (g : Gebruiker) : art_Ea1_college g = none ↔ g = .hoofd := by cases g <;> decide

/-! ## Art. Ea 6: wie voor de voorzieningen zorgt -/

/-- Wie de gebruiker in staat stelt veilig met de programmatuur te werken. -/
@[artikel "Ea 6" 1, artikel "Ea 6" 7]
inductive Voorziener where
  | college | dagelijksBestuurWaterschap | kiesraad
  deriving DecidableEq, Repr

/-- Art. Ea 6 lid 1 en 7: burgemeester en wethouders, behalve voor het centraal stembureau van een waterschap (het dagelijks bestuur) en voor
de Kiesraad zelf. Interpretatiekeuze: voor het hoofdstembureau is het het college dat het instelde (art. E 10 en E 11), ook al noemt art. Ea 1
dat niet. Lid 7 noemt de Kiesraad bij de Tweede Kamer; via art. Q 7 en Y 2 geldt het ook voor de Eerste Kamer en het Europees Parlement. -/
@[artikel "Ea 6" 1, artikel "Ea 6" 7]
def art_Ea6_voorziener (orgaan : Vertegenwoordiging) : Gebruiker → Voorziener
  | .centraal => match art_E15_centraalStembureau orgaan with
    | .kiesraad => .kiesraad
    | .waterschap => .dagelijksBestuurWaterschap
    | _ => .college
  | _ => .college

/-- De Kiesraad zorgt alleen voor zijn eigen apparatuur, en alleen als hij zelf centraal stembureau is. -/
theorem art_Ea6_kiesraadAlleenZichzelf (orgaan : Vertegenwoordiging) (g : Gebruiker) :
    art_Ea6_voorziener orgaan g = .kiesraad ↔ g = .centraal ∧ art_E15_centraalStembureau orgaan = .kiesraad := by
  cases g <;> cases orgaan <;> decide

/-- Art. Ea 6 lid 2: de verklaring dat de voorzieningen aan de aansluitvoorschriften voldoen: tijdig onderzocht en openbaar, en (behalve bij
de Kiesraad zelf, lid 7) naar de Kiesraad gestuurd. -/
@[artikel "Ea 6" 2, artikel "Ea 6" 7]
def art_Ea6_lid2_verklaringInOrde (v : Voorziener) (tijdigOnderzocht openbaar aanKiesraad : Bool) : Bool :=
  tijdigOnderzocht && openbaar && (aanKiesraad || v == .kiesraad)

/-- Alleen de Kiesraad hoeft zijn verklaring niet aan de Kiesraad te sturen; openbaar maken moet hij haar ook. -/
theorem art_Ea6_lid2_kiesraad (v : Voorziener) :
    (art_Ea6_lid2_verklaringInOrde v true true false = true ↔ v = .kiesraad) ∧ art_Ea6_lid2_verklaringInOrde v true false true = false := by
  cases v <;> decide

/-! ## Art. Ea 2, Ea 3 en Ea 5: maken, toetsen en openbaar maken -/

/-- Een wijziging na de toets (art. Ea 5 lid 2 en 3). -/
@[artikel "Ea 5" 2, artikel "Ea 5" 3]
structure Wijziging where
  ondergeschikt : Bool
  /-- Lid 2 onder a: raakt hoe hoofdstuk P wordt toegepast om zetels toe te wijzen. -/
  raaktZeteltoewijzing : Bool := false
  /-- Lid 2 onder b: raakt een onderdeel dat de beveiliging dient. -/
  raaktBeveiliging : Bool := false
  /-- Lid 3: het gewijzigde onderdeel is opnieuw getoetst. -/
  opnieuwGetoetst : Bool := false
  deriving DecidableEq, Repr

/-- Art. Ea 5 lid 2: kan deze wijziging zonder nieuwe toets? -/
@[artikel "Ea 5" 2]
def Wijziging.zonderToets (w : Wijziging) : Bool := w.ondergeschikt && !w.raaktZeteltoewijzing && !w.raaktBeveiliging

/-- Art. Ea 2 lid 2 en Ea 5: de Kiesraad mag de programmatuur beschikbaar stellen als een onafhankelijke instantie haar heeft getoetst, met alle
latere wijzigingen die dat nodig hadden. -/
@[artikel "Ea 2" 2, artikel "Ea 5" 1, artikel "Ea 5" 2, artikel "Ea 5" 3]
def art_Ea2_magBeschikbaarStellen (onafhankelijkGetoetst : Bool) (wijzigingen : List Wijziging) : Bool :=
  onafhankelijkGetoetst && wijzigingen.all fun w => w.zonderToets || w.opnieuwGetoetst

/-- **Aan de zetelverdeling verandert na de toets niets meer zonder nieuwe toets**, hoe klein de wijziging ook is. -/
theorem art_Ea5_zetelsAltijdGetoetst (l : List Wijziging) (w : Wijziging) (hw : w ∈ l) (hz : w.raaktZeteltoewijzing = true)
    (h : art_Ea2_magBeschikbaarStellen true l = true) : w.opnieuwGetoetst = true := by
  simp only [art_Ea2_magBeschikbaarStellen, Bool.true_and, List.all_eq_true] at h
  simpa [Wijziging.zonderToets, hz] using h w hw

/-- Wat de Kiesraad over de programmatuur openbaar maakt. -/
@[artikel "Ea 3" 1, artikel "Ea 3" 4, artikel "Ea 5" 4]
inductive OpenbaarStuk where
  /-- Art. Ea 3 lid 1 onder a. -/
  | technischeGegevens
  /-- Art. Ea 3 lid 1 onder b: als er centrale voorzieningen zijn. -/
  | centraleVoorzieningen
  /-- Art. Ea 3 lid 3 en 4: hoe de programmatuur hoofdstuk P toepast, met de uitkomst van de toets. -/
  | specificatieMetToets
  /-- Art. Ea 5 lid 4: de uitkomst van de toets op programmatuur en voorschriften, en gegevens over kleine wijzigingen. -/
  | uitkomstToets
  deriving DecidableEq, Repr

/-- Art. Ea 3 lid 1, 2 en 4 en Ea 5 lid 4: moet het stuk openbaar zijn? Alleen van lid 1 kan de Kiesraad afwijken, om zwaarwegende redenen van
beveiliging. -/
@[artikel "Ea 3" 1, artikel "Ea 3" 2, artikel "Ea 3" 4, artikel "Ea 5" 4]
def OpenbaarStuk.openbaar (centraleVoorzieningen beveiligingVerzetZich : Bool) : OpenbaarStuk → Bool
  | .technischeGegevens => !beveiligingVerzetZich
  | .centraleVoorzieningen => centraleVoorzieningen && !beveiligingVerzetZich
  | .specificatieMetToets | .uitkomstToets => true

/-- **Hoe de zetels worden berekend, blijft altijd openbaar.** De beveiliging kan een reden zijn om technische gegevens achter te houden, niet
om de rekenregels of de uitkomst van de toets te verzwijgen. -/
theorem art_Ea3_rekenregelsOpenbaar (c : Bool) (s : OpenbaarStuk) :
    s.openbaar c true = true ↔ s = .specificatieMetToets ∨ s = .uitkomstToets := by cases s <;> cases c <;> decide

/-! ## Art. Ea 4, Ea 10, Ea 11 en Ea 13: voorschriften, aanwijzing en onderbreking -/

/-- Wie zich aan welke voorschriften houdt. -/
@[artikel "Ea 4" 1, artikel "Ea 10" 1, artikel "Ea 10" 2]
inductive Geadresseerde where
  /-- De voorziener, gebonden aan de aansluitvoorschriften. -/
  | voorziener
  /-- Het bureau, gebonden aan de gebruiksvoorschriften (art. Ea 7 lid 2). -/
  | gebruiker
  deriving DecidableEq, Repr

/-- Een beheersaanwijzing van de Kiesraad (art. Ea 10). -/
@[artikel "Ea 10"]
structure Beheersaanwijzing where
  aan : Geadresseerde
  /-- Lid 1 en 2 onder a: de geadresseerde houdt zich niet aan zijn voorschriften. -/
  tekortgeschoten : Bool := false
  /-- Lid 1 en 2 onder b. -/
  onvoorzieneOmstandigheden : Bool := false
  werkingInGevaar : Bool := true
  /-- Lid 3. -/
  evenredig : Bool := true
  /-- Lid 4. -/
  termijn : Option Dag
  deriving DecidableEq, Repr

/-- Art. Ea 10: mag de Kiesraad deze aanwijzing geven? -/
@[artikel "Ea 10"]
def Beheersaanwijzing.toegestaan (b : Beheersaanwijzing) : Bool :=
  (b.tekortgeschoten || b.onvoorzieneOmstandigheden) && b.werkingInGevaar && b.evenredig && b.termijn.isSome

/-- Art. Ea 12 lid 1: alles wat de betrouwbare of veilige werking in gevaar bracht, komt in een rapportage. -/
@[artikel "Ea 12" 1]
def art_Ea12_inRapportage (onregelmatigheidVastgesteld werkingInGevaarGeweest : Bool) : Bool :=
  onregelmatigheidVastgesteld && werkingInGevaarGeweest

/-- **Een slordigheid zonder gevaar levert geen aanwijzing op**, en over elk geval waarin de Kiesraad wel een aanwijzing mocht geven, hoort het
gekozen orgaan achteraf (art. Ea 12 lid 3). -/
theorem art_Ea10_alleenBijGevaar (b : Beheersaanwijzing) :
    (b.werkingInGevaar = false → b.toegestaan = false) ∧
      (b.toegestaan = true → art_Ea12_inRapportage true b.werkingInGevaar = true) := by
  constructor
  · intro h; simp [Beheersaanwijzing.toegestaan, h]
  · intro h; simp only [Beheersaanwijzing.toegestaan, Bool.and_eq_true] at h; simp [art_Ea12_inRapportage, h.1.1.2]

/-- Waarom de Kiesraad het gebruik kan onderbreken (art. Ea 11 lid 1). -/
@[artikel "Ea 11" 1]
inductive Onderbrekingsgrond where
  | a_aanwijzingNietNageleefd | b_ernstigeStoringOfDreiging | c_misbruikOfDreiging
  deriving DecidableEq, Repr

/-- Art. Ea 11 lid 1 en 2: onderbreken is een uiterst middel: eerst instructies en een beheersaanwijzing, tenzij die niet kunnen of niet
helpen. -/
@[artikel "Ea 11" 1, artikel "Ea 11" 2]
def art_Ea11_magOnderbreken (gronden : List Onderbrekingsgrond) (instructiesKunnenHelpen aanwijzingKanHelpen : Bool) : Bool :=
  !gronden.isEmpty && !instructiesKunnenHelpen && !aanwijzingKanHelpen

/-- Hoe het met de programmatuur staat bij een gebruiker. -/
@[artikel "Ea 6" 3, artikel "Ea 11" 1, artikel "Ea 13"]
inductive Programmatuurstand where
  | beschikbaar
  /-- De Kiesraad stelt haar bij deze verkiezing niet beschikbaar. -/
  | nietBeschikbaar
  /-- Het gebruik is onderbroken: door de Kiesraad, of door de voorziener zelf (art. Ea 6 lid 3). -/
  | onderbroken (door : Voorziener)
  deriving DecidableEq, Repr

/-- Art. Ea 13: wanneer de bepalingen over de programmatuur niet gelden, en de uitslag dus zonder haar wordt vastgesteld: als de Kiesraad haar
niet beschikbaar stelt, of het gebruik onderbreekt of doet onderbreken. -/
@[artikel "Ea 13"]
def Programmatuurstand.zonder : Programmatuurstand → Bool
  | .beschikbaar => false
  | .nietBeschikbaar => true
  | .onderbroken door => door == .kiesraad

/-- Art. Ea 7 lid 1 en Ya 3b: moet het bureau de programmatuur gebruiken? In Europees Nederland altijd, behalve in de gevallen van art. Ea 13. In
Bonaire, Sint Eustatius en Saba alleen als Kiesraad en bestuurscollege dat afspreken; `afspraakBES` is `none` in Europees Nederland. -/
@[artikel "Ea 7" 1, artikel "Ya 3b" 1]
def art_Ea7_gebruiksplicht (stand : Programmatuurstand) (afspraakBES : Option Bool := none) : Bool :=
  !stand.zonder && afspraakBES.getD true

/-- **Zet de gemeente zelf het programma stil, dan blijft het bureau verplicht het te gebruiken.** Art. Ea 13 kent alleen de onderbreking door de
Kiesraad. Burgemeester en wethouders moeten dus contact opnemen (art. Ea 6 lid 6), zodat de Kiesraad het gebruik kan doen onderbreken; pas dan
mag er zonder worden gerekend. -/
theorem art_Ea13_onderbrekingGemeente :
    art_Ea7_gebruiksplicht (.onderbroken .college) = true ∧ art_Ea7_gebruiksplicht (.onderbroken .kiesraad) = false ∧
      art_Ea7_gebruiksplicht .nietBeschikbaar = false := by decide

/-- Alleen in Caribisch Nederland is het gebruik een afspraak. -/
theorem art_Ya3b_afspraak (s : Programmatuurstand) :
    art_Ea7_gebruiksplicht s (some false) = false ∧ art_Ea7_gebruiksplicht s (some true) = art_Ea7_gebruiksplicht s := by
  cases s <;> simp [art_Ea7_gebruiksplicht]

/-- De hoofdstukken waarvan de regels over programmatuur wegvallen: volgens art. Ea 13, en volgens art. Ya 3b lid 2 als men op een eiland zonder
werkt. -/
@[artikel "Ea 13", artikel "Ya 3b" 2]
def hoofdstukkenZonderProgrammatuur (afspraakBES : Bool) : List String := if afspraakBES then ["Ea", "O", "P"] else ["Na", "O", "P"]

/-- **Art. Ya 3b vergeet hoofdstuk Na.** Het stembureau van het openbaar lichaam is er het gemeentelijk stembureau, en dat werkt volgens hoofdstuk
Na. Art. Ya 3b lid 2 zet alleen hoofdstuk Ea en de regels in O en P opzij. -/
theorem art_Ya3b_zonderNa : (hoofdstukkenZonderProgrammatuur true).contains "Na" = false ∧
    (hoofdstukkenZonderProgrammatuur false).contains "Na" = true ∧ Gebruiker.gemeentelijk.vaststelling .tweedeKamer = "Na 26" := by decide

/-! ## Art. Ea 8 en Ea 9: samenwerken en melden -/

/-- Art. Ea 8 lid 4: het samenwerkingsprotocol is openbaar vóór de dag van de kandidaatstelling. -/
@[artikel "Ea 8" 4]
def art_Ea8_lid4_tijdig (openbaar kandidaatstelling : Dag) : Bool := decide (openbaar < kandidaatstelling)

/-- De gevallen waarvoor het samenwerkingsprotocol een procedure heeft. -/
@[artikel "Ea 8" 3]
inductive Protocolgeval where
  /-- Onder a en b: iemand houdt zich niet aan zijn voorschriften. -/
  | voorschriftGeschonden (door : Geadresseerde)
  /-- Onder c: een storing, aantasting, misbruik, of het vermoeden of de dreiging daarvan. -/
  | storingOfMisbruik
  deriving DecidableEq, Repr

/-- Art. Ea 8 lid 3 naast Ea 10 en Ea 11: welke grond voor ingrijpen bij het geval hoort. -/
@[artikel "Ea 8" 3, artikel "Ea 11" 1]
def Protocolgeval.ingrijpen : Protocolgeval → Beheersaanwijzing ⊕ List Onderbrekingsgrond
  | .voorschriftGeschonden g => .inl { aan := g, tekortgeschoten := true, termijn := none }
  | .storingOfMisbruik => .inr [.b_ernstigeStoringOfDreiging, .c_misbruikOfDreiging]

/-- **Het protocol geeft zelf geen bevoegdheid**: een aanwijzing zonder termijn mag niet, en bij een storing mag de Kiesraad pas onderbreken als
niets anders helpt. -/
theorem art_Ea8_geenEigenBevoegdheid (c : Protocolgeval) :
    match c.ingrijpen with
    | .inl aanwijzing => aanwijzing.toegestaan = false ∧ ({ aanwijzing with termijn := some 0 } : Beheersaanwijzing).toegestaan = true
    | .inr gronden => art_Ea11_magOnderbreken gronden false true = false ∧ art_Ea11_magOnderbreken gronden false false = true := by
  cases c with
  | voorschriftGeschonden g => cases g <;> exact ⟨rfl, rfl⟩
  | storingOfMisbruik => exact ⟨rfl, rfl⟩

/-- Art. Ea 9 lid 3: ieder kan een storing of dreiging melden, schriftelijk en onderbouwd. De Kiesraad maakt de meldingen openbaar. -/
@[artikel "Ea 9" 3]
def art_Ea9_lid3_melding (schriftelijk onderbouwd : Bool) : Bool := schriftelijk && onderbouwd

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- Na de toets kan alleen een ondergeschikte wijziging zonder nieuwe toets, en niet aan de zetels of de beveiliging. -/
theorem art_Ea5_elkeEis (o z b g : Bool) : (Wijziging.mk o z b g).zonderToets = true ↔ o = true ∧ z = false ∧ b = false := by cases o <;> cases z <;> cases b <;> cases g <;> decide

/-- In de rapportage komt wat is vastgesteld en gevaar opleverde; een melding is schriftelijk en onderbouwd. -/
theorem art_Ea9_Ea12_elkeEis (a b : Bool) : (art_Ea12_inRapportage a b = true ↔ a = true ∧ b = true) ∧ (art_Ea9_lid3_melding a b = true ↔ a = true ∧ b = true) := by cases a <;> cases b <;> decide

/-- Het protocol op de dag van de kandidaatstelling zelf openbaar maken is te laat. -/
theorem art_Ea8_dagErvoor (k : Nat) : art_Ea8_lid4_tijdig k k = false ∧ art_Ea8_lid4_tijdig k (k + 1) = true := by simp [art_Ea8_lid4_tijdig]

/-- Een kleine wijziging kan zonder toets, een grote na een nieuwe toets; is de eerste toets er niet geweest, dan helpt niets. -/
theorem art_Ea2_gevallen (g : Bool) : art_Ea2_magBeschikbaarStellen true [{ ondergeschikt := true }] = true ∧ art_Ea2_magBeschikbaarStellen true [{ ondergeschikt := false, opnieuwGetoetst := g }] = g ∧
    art_Ea2_magBeschikbaarStellen false [{ ondergeschikt := true, opnieuwGetoetst := g }] = false := by cases g <;> decide

end Wetgeving.Kieswet
