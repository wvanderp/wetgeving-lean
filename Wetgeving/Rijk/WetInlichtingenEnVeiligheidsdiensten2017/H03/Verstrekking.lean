import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H03.Toestemming
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H05.Kennisneming

/-!
# Wiv 2017, § 3.4: gegevens verstrekken (art. 61–70, met 88 en 89 voor het buitenland)

Bron: zie `H01/Begrippen.lean`.

`Verstrekking.toegestaan` brengt de wegen samen waarlangs gegevens een dienst verlaten. Persoonsgegevens moeten daarnaast
voldoen aan art. 69.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-! ## Naar het buitenland: de weging van art. 88 -/

/-- Art. 88 lid 3: de criteria die in ieder geval worden gewogen. -/
@[artikel "88" 3]
inductive Wegingscriterium where
  | democratischeInbedding | mensenrechten | professionaliteit | bevoegdheden | gegevensbescherming
  deriving DecidableEq, Repr

def Wegingscriterium.alle : List Wegingscriterium :=
  [.democratischeInbedding, .mensenrechten, .professionaliteit, .bevoegdheden, .gegevensbescherming]

/-- De uitkomst van een weging (art. 88 lid 2 en 5). -/
@[artikel "88" 2, artikel "88" 5]
structure Weging where
  betrokken : List Wegingscriterium
  /-- Er kunnen regulier gegevens worden verstrekt (art. 64 lid 1 onder b, a contrario). -/
  regulierVerstrekken : Bool
  /-- Art. 89 lid 6: aan de samenwerking zijn risico's verbonden. -/
  risicos : Bool
  /-- Lid 4: wie toestemming gaf. Het hoofd alleen met mandaat. -/
  toestemming : Option Verlener
  hoofdGemandateerd : Bool := false
  /-- Lid 5: omstandigheden vragen om een nieuwe weging. -/
  verouderd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 88 lid 2–5: is er een geldige samenwerkingsrelatie? -/
@[artikel "88" 1, artikel "88" 2, artikel "88" 3, artikel "88" 4, artikel "88" 5]
def Weging.relatie (w : Weging) : Bool :=
  Wegingscriterium.alle.all (w.betrokken.contains ·) && !w.verouderd &&
    (w.toestemming == some .minister || (w.toestemming == some .hoofd && w.hoofdGemandateerd))

/-- **Geen samenwerking zonder naar de mensenrechten te kijken.** De wet schrijft voor dat het criterium wordt gewogen, niet
hoe zwaar: ook met een land dat de mensenrechten schendt kan een relatie bestaan. -/
theorem art88_mensenrechten (w : Weging) (h : w.betrokken.contains .mensenrechten = false) : w.relatie = false := by
  have h' : Wegingscriterium.mensenrechten ∉ w.betrokken := by simpa using h
  simp [Weging.relatie, Wegingscriterium.alle, h']

/-! ## Aan wie (art. 61–64, 66 en 67) -/

/-- Aan wie een dienst gegevens geeft. -/
@[artikel "61", artikel "62" 1, artikel "63" 1, artikel "64" 1, artikel "66" 1, artikel "67" 1]
inductive Ontvanger where
  /-- Art. 61: een ambtenaar die zelf voor de dienst werkt. -/
  | eigenAmbtenaar
  /-- Art. 62 lid 1 onder a. -/
  | minister
  /-- Art. 62 lid 1 onder b, bijvoorbeeld een burgemeester. -/
  | bestuursorgaan
  /-- Art. 62 lid 1 onder c. -/
  | persoonOfInstantie
  /-- Art. 62 lid 1 onder d en 64. `none`: er is nooit gewogen. -/
  | buitenlandseDienst (w : Option Weging)
  /-- Art. 62 lid 1 onder d: een internationaal beveiligings- of inlichtingenorgaan. -/
  | internationaalOrgaan
  /-- Art. 66: het aangewezen lid van het openbaar ministerie. -/
  | openbaarMinisterie
  /-- Art. 67: bij of krachtens AMvB aangewezen, met een publieke taak. -/
  | aangewezenInstantie
  /-- Art. 63: wie op grond van de regeling van art. 8 lid 2 onder f of 10 lid 2 onder g om naslag vraagt. -/
  | naslagverzoeker
  deriving DecidableEq, Repr

/-- Een buitenlandse dienst met een relatie waarbinnen regulier wordt verstrekt. -/
@[artikel "62" 1, artikel "64" 1]
def Ontvanger.reguliereRelatie : Ontvanger → Bool
  | .buitenlandseDienst (some w) => w.relatie && w.regulierVerstrekken
  | _ => false

/-- Een voorgenomen verstrekking. -/
structure Verstrekking where
  aan : Ontvanger
  /-- Art. 61: noodzakelijk voor de taak; art. 62: de ontvanger "aangaat"; art. 66 en 67: van belang voor de ontvanger; art.
  89 lid 1: de belangen van de ontvanger zijn niet onverenigbaar met die van de dienst en de eigen taak verzet zich niet. -/
  passend : Bool
  /-- Art. 64 lid 1 en 67 lid 1: een dringende en gewichtige reden. -/
  dringendeReden : Bool := false
  /-- Ongeëvalueerd: de dienst heeft niet gekeken wat erin staat. -/
  ongeevalueerd : Bool := false
  toestemmingMinister : Bool := false
  /-- Art. 66 lid 3: vertrouwelijke communicatie tussen advocaat en cliënt. -/
  advocatencommunicatie : Bool := false
  toestemmingRechtbank : Bool := false
  deriving DecidableEq, Repr

/-- Art. 61–64, 66, 67 en 89 lid 1 en 2: mag de verstrekking? -/
@[artikel "61", artikel "62" 1, artikel "62" 3, artikel "63" 1, artikel "64" 1, artikel "64" 2, artikel "66" 1, artikel "66"
  3, artikel "67" 1,
  artikel "89" 1, artikel "89" 2]
def Verstrekking.toegestaan (v : Verstrekking) : Bool :=
  v.passend && match v.aan with
    | .buitenlandseDienst _ =>
      if v.aan.reguliereRelatie then !v.ongeevalueerd || v.toestemmingMinister else v.dringendeReden && v.toestemmingMinister
    | .openbaarMinisterie => !v.advocatencommunicatie || v.toestemmingRechtbank
    | .aangewezenInstantie => v.dringendeReden
    | _ => true

/-- Art. 64 lid 3 en 89 lid 2: de commissie van toezicht hoort terstond van de toestemming. -/
@[artikel "64" 3, artikel "89" 2]
def Verstrekking.meldenAanToezicht (v : Verstrekking) : Bool :=
  v.toestemmingMinister && v.ongeevalueerd && match v.aan with
    | .buitenlandseDienst _ => true
    | _ => false

/-- **Ongeëvalueerde gegevens gaan nooit naar een buitenlandse dienst zonder toestemming van de minister, en de commissie van
toezicht hoort er altijd van.** Dat geldt met en zonder samenwerkingsrelatie. -/
theorem ongeevalueerd_buitenland (v : Verstrekking) (w : Option Weging) (ha : v.aan = .buitenlandseDienst w) (ho
    : v.ongeevalueerd = true)
    (h : v.toegestaan = true) : v.toestemmingMinister = true ∧ v.meldenAanToezicht = true := by
  have hm : v.toestemmingMinister = true := by
    simp only [Verstrekking.toegestaan, ha, ho] at h
    cases hr : (Ontvanger.buitenlandseDienst w).reguliereRelatie <;> simp_all
  exact ⟨hm, by simp [Verstrekking.meldenAanToezicht, ha, ho, hm]⟩

/-- Zonder relatie, of met een relatie waarin regulier niet wordt verstrekt, kan het alleen om een dringende reden en met de
minister. -/
theorem art64_zonderRelatie (v : Verstrekking) (w : Option Weging) (ha : v.aan = .buitenlandseDienst w)
    (hr : (Ontvanger.buitenlandseDienst w).reguliereRelatie = false) (h : v.toegestaan = true) :
    v.dringendeReden = true ∧ v.toestemmingMinister = true := by
  simp only [Verstrekking.toegestaan, ha, hr] at h
  simp_all

/-- **Voor internationale organen is de wet losser.** Art. 62 noemt ze naast de diensten met een relatie, maar de weging van
art. 88 en de regels over ongeëvalueerde gegevens zien alleen op diensten van andere landen. -/
theorem internationaalOrgaan_losser :
    (Verstrekking.mk .internationaalOrgaan true false true false false false).toegestaan = true ∧
      (Verstrekking.mk (.buitenlandseDienst none) true false true false false false).toegestaan = false := by decide

/-- Art. 89 lid 2: een toestemming voor opeenvolgende verstrekkingen geldt ten hoogste twaalf maanden. -/
@[artikel "89" 2]
def art89_lid2_looptijd (vanaf dag : Dag) : Bool := decide (vanaf ≤ dag) && decide (dag < (Termijn.maanden 12).eind vanaf)

/-- Wie op 9 februari 2024 toestemming kreeg, kan tot en met 8 februari 2025 verstrekken. -/
theorem art89_lid2_jaar : art89_lid2_looptijd (Datum.nr ⟨2024, 2, 9⟩) (Datum.nr ⟨2025, 2, 8⟩) = true ∧
    art89_lid2_looptijd (Datum.nr ⟨2024, 2, 9⟩) (Datum.nr ⟨2025, 2, 9⟩) = false := by decide +kernel

/-! ## Naslag (art. 63) -/

/-- Een verzoek om naslag. -/
@[artikel "63" 2, artikel "63" 3]
structure Naslagverzoek where
  aanMinister : Bool
  identificerendeGegevens : Bool
  aanleiding : Bool
  /-- Lid 2 onder b: de persoon stemt in. -/
  instemming : Bool := false
  /-- Lid 3: vragen om instemming zou het verzoek minder effectief maken. -/
  instemmingSchaadt : Bool := false
  overPersoon : Bool := true
  deriving DecidableEq, Repr

/-- Art. 63 lid 1–3. Lid 2 onder b zegt "voor zover van toepassing"; we lezen: altijd bij een persoon, tenzij lid 3 geldt. -/
@[artikel "63" 1, artikel "63" 2, artikel "63" 3]
def Naslagverzoek.volledig (n : Naslagverzoek) : Bool :=
  n.aanMinister && n.identificerendeGegevens && n.aanleiding && (!n.overPersoon || n.instemming || n.instemmingSchaadt)

/-- Een naslagverzoek over iemand die niet meedoet, moet zeggen waarom vragen niet kan. -/
theorem art63_heimelijk (n : Naslagverzoek) (h : n.volledig = true) (hp : n.overPersoon = true) (hi : n.instemming = false) :
    n.instemmingSchaadt = true := by
  simp_all [Naslagverzoek.volledig]

/-- Art. 62 lid 2 en 63 lid 4: wie de mededeling doet. Naslag gaat via de minister, of via het hoofd als de regeling dat zegt. -/
@[artikel "62" 2, artikel "63" 4]
def mededelingDoor (aan : Ontvanger) (aardVraagtMinister hoofdVolgensRegeling : Bool) : List Verlener :=
  if aan == .naslagverzoeker then .minister :: (if hoofdVolgensRegeling then [.hoofd] else [])
  else if aardVraagtMinister then [.minister] else doorgemandateerd

theorem art63_lid4_nietAmbtenaar (a h : Bool) : Verlener.aangewezenAmbtenaar ∉ mededelingDoor .naslagverzoeker a h := by
  cases a <;> cases h <;> decide

/-! ## De derdenregel (art. 65) -/

/-- Art. 65 lid 2: bij deze ontvangers is het verbod om door te geven verplicht. -/
@[artikel "65" 1, artikel "65" 2, artikel "89" 3]
def Ontvanger.derdenregelVerplicht : Ontvanger → Bool
  | .buitenlandseDienst _ | .internationaalOrgaan => true
  | _ => false

/-- Art. 65 lid 1–3: mag de ontvanger de gegevens doorgeven? -/
@[artikel "65" 1, artikel "65" 2, artikel "65" 3]
def magDoorgeven (aan : Ontvanger) (voorwaardeGesteld : Bool) (alsnogToestemming : Option Verlener) : Bool :=
  !(aan.derdenregelVerplicht || voorwaardeGesteld) || alsnogToestemming == some .minister || alsnogToestemming == some .hoofd

/-- **Een buitenlandse dienst mag nooit op eigen gezag doorgeven**, ook niet als de voorwaarde vergeten is. (Of hij zich
eraan houdt, kan deze wet niet regelen.) -/
theorem art65_buitenland (w : Option Weging) (g : Bool) : magDoorgeven (.buitenlandseDienst w) g none = false := by
  cases g <;> simp [magDoorgeven, Ontvanger.derdenregelVerplicht]

/-! ## Vorm (art. 66 lid 2 en 3, 67 lid 2 en 68) -/

/-- Moet de mededeling vooraf schriftelijk? Ja aan het openbaar ministerie (art. 66), aan een aangewezen instantie (art. 67)
en bij persoonsgegevens waarop de ontvanger maatregelen kan baseren (art. 68 lid 1). -/
@[artikel "66" 1, artikel "67" 1, artikel "68" 1]
def Verstrekking.schriftelijkVereist (v : Verstrekking) (persoonsgegevens maatregelenMogelijk : Bool) : Bool :=
  v.aan == .openbaarMinisterie || v.aan == .aangewezenInstantie || (persoonsgegevens && maatregelenMogelijk)

/-- Art. 66 lid 2 en 3, 67 lid 2 en 68 lid 2: mondeling mag bij spoed, mits zo spoedig mogelijk schriftelijk bevestigd. Bij
communicatie tussen advocaat en cliënt mag het nooit. -/
@[artikel "66" 2, artikel "66" 3, artikel "67" 2, artikel "68" 2]
def Verstrekking.vormInOrde (v : Verstrekking) (persoonsgegevens maatregelenMogelijk schriftelijk spoed bevestigd : Bool)
    : Bool :=
  !v.schriftelijkVereist persoonsgegevens maatregelenMogelijk || schriftelijk ||
    (spoed && bevestigd && !(v.aan == .openbaarMinisterie && v.advocatencommunicatie))

/-- Wat een advocaat met zijn cliënt besprak, belt de dienst niet even door aan de officier: er is altijd de rechtbank en
altijd papier. -/
theorem art66_lid3_advocaat (v : Verstrekking) (ha : v.aan = .openbaarMinisterie) (hc : v.advocatencommunicatie = true)
    (p m s b : Bool)
    (h : v.toegestaan = true ∧ v.vormInOrde p m s b b = true) : v.toestemmingRechtbank = true ∧ s = true := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · simp_all [Verstrekking.toegestaan]
  · cases s <;> simp_all [Verstrekking.vormInOrde, Verstrekking.schriftelijkVereist]

/-- Art. 66 lid 4, 68 lid 3 en 69 lid 4: inzage in de onderliggende gegevens. Het openbaar ministerie heeft er recht op
(`verzoek`), voor anderen is het een keuze van de dienst; steeds alleen voor zover nodig om de juistheid te beoordelen. Wie
inzage krijgt, valt onder de geheimhouding van art. 135 en 136. -/
@[artikel "66" 4, artikel "68" 3, artikel "69" 4]
def inzageOnderliggend (aan : Ontvanger) (nodigVoorJuistheid verzoek dienstWil : Bool) : Bool :=
  nodigVoorJuistheid && (if aan == .openbaarMinisterie then verzoek else dienstWil)

/-- Wil de dienst niet, dan ziet een burgemeester de onderbouwing niet, en de officier van justitie wel. -/
theorem inzage_verschil : inzageOnderliggend .bestuursorgaan true true false = false ∧
    inzageOnderliggend .openbaarMinisterie true true false = true := by decide

/-! ## Oude en onzekere persoonsgegevens (art. 69 en 70) -/

/-- Een persoonsgegeven dat wordt verstrekt. -/
@[artikel "69"]
structure Persoonsgegeven where
  juistheidVastTeStellen : Bool
  verwerkt : Dag
  /-- Sindsdien zijn over deze persoon nieuwe gegevens verwerkt. -/
  nieuweSindsdien : Bool
  /-- Lid 3: de betrokkene legde een verklaring over (art. 77 lid 1). -/
  verklaringBetrokkene : Bool := false
  deriving DecidableEq, Repr

/-- Art. 69 lid 1: het gegeven is onzeker of ouder dan tien jaar. -/
@[artikel "69" 1]
def Persoonsgegeven.beperkt (g : Persoonsgegeven) (dag : Dag) : Bool :=
  !g.juistheidVastTeStellen || (decide ((Termijn.jaren 10).eind g.verwerkt < dag) && !g.nieuweSindsdien)

/-- Art. 69 lid 2: wie zulke gegevens toch kan krijgen. Onder b vallen instanties die opsporen en vervolgen; hier is dat het
openbaar ministerie. -/
@[artikel "69" 2]
def Ontvanger.beperktToegestaan (o : Ontvanger) (bijzonderGevalVanMinister : Bool) : Bool :=
  match o with
  | .buitenlandseDienst _ | .internationaalOrgaan | .openbaarMinisterie => true
  | _ => bijzonderGevalVanMinister

/-- Wat bij de verstrekking wordt vermeld en vastgelegd. -/
@[artikel "69" 3, artikel "70"]
structure Vermelding where
  betrouwbaarheidEnOuderdom : Bool
  verklaringMeegestuurd : Bool
  aangetekend : Bool
  deriving DecidableEq, Repr

/-- Art. 69 en 70 (via art. 89 lid 3 ook voor het buitenland): mag dit persoonsgegeven zo worden verstrekt? -/
@[artikel "69" 1, artikel "69" 2, artikel "69" 3, artikel "70", artikel "89" 3]
def Persoonsgegeven.verstrekkingInOrde (g : Persoonsgegeven) (aan : Ontvanger) (dag : Dag) (bijzonderGeval : Bool) (v
    : Vermelding) : Bool :=
  (!g.beperkt dag || (aan.beperktToegestaan bijzonderGeval && v.betrouwbaarheidEnOuderdom &&
    (!art77_verklaringBewaard true g.verklaringBetrokkene false || v.verklaringMeegestuurd))) &&
      aantekeningGehouden true v.aangetekend

/-- **Een gerucht gaat makkelijker naar een buitenlandse dienst dan naar een burgemeester.** Onzekere gegevens mogen zonder
besluit van de minister naar het buitenland en naar justitie, maar niet naar een bestuursorgaan. -/
theorem art69_buitenlandMakkelijker (w : Option Weging) (g : Persoonsgegeven) (dag : Dag) (h : g.juistheidVastTeStellen = false) :
    g.verstrekkingInOrde (.buitenlandseDienst w) dag false ⟨true, true, true⟩ = true ∧
      g.verstrekkingInOrde .bestuursorgaan dag false ⟨true, true, true⟩ = false := by
  simp [Persoonsgegeven.verstrekkingInOrde, Persoonsgegeven.beperkt, h, Ontvanger.beperktToegestaan, aantekeningGehouden]

/-- Wat de betrokkene bij zijn gegevens liet voegen, reist mee met een onzeker gegeven. -/
theorem art69_lid3_verklaring (g : Persoonsgegeven) (aan : Ontvanger) (dag : Dag) (b : Bool) (v : Vermelding) (hg
    : g.beperkt dag = true)
    (hk : g.verklaringBetrokkene = true) (h : g.verstrekkingInOrde aan dag b v = true) : v.verklaringMeegestuurd = true := by
  simp_all [Persoonsgegeven.verstrekkingInOrde, art77_verklaringBewaard]

/-- Precies tien jaar oud mag nog gewoon; een dag later niet meer. Het gaat om de laatste verwerking: elke nieuwe verwerking
begint een nieuwe termijn. -/
theorem art69_tienJaar :
    (Persoonsgegeven.mk true (Datum.nr ⟨2014, 2, 9⟩) false false).beperkt (Datum.nr ⟨2024, 2, 9⟩) = false ∧
      (Persoonsgegeven.mk true (Datum.nr ⟨2014, 2, 9⟩) false false).beperkt (Datum.nr ⟨2024, 2, 10⟩) = true ∧
      (Persoonsgegeven.mk true (Datum.nr ⟨2014, 2, 9⟩) true false).beperkt (Datum.nr ⟨2024, 2, 10⟩) = false := by decide +kernel

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
