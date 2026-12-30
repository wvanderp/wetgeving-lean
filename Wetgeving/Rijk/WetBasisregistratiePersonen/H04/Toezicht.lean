import Basis.Verwijzing
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.OpenbareLichamen
import Wetgeving.Rijk.WetBasisregistratiePersonen.H03.Verstrekking

/-!
# Wet BRP, hoofdstuk 4, afdeling 1, 2 en 2a: toezicht, overgangsbepalingen en experimenten
(art. 4.1–4.16a)

Bron: BWBR0033715, toestand 1 oktober 2026 (zie `H01/Algemeen.lean`). Art. 4.14 is vervallen.

De overgangsbepalingen (art. 4.4–4.16) gelden tot een bij koninklijk besluit te bepalen datum.
Of die datum op de peildatum al is verstreken, is invoer.
-/

namespace Wetgeving.WetBasisregistratiePersonen

/-! ## Afdeling 1: toezicht, onderzoek en informatieverstrekking -/

/-- Art. 4.1 lid 1: de artikelen van de UAVG die van overeenkomstige toepassing zijn op de
Autoriteit persoonsgegevens. -/
@[artikel "4.1" 1]
def art4_1_lid1_uavgArtikelen : List Nat := [14, 15, 16, 17, 18, 19, 20, 21, 38]

/-- Art. 4.1 lid 2: bij de uitvoering van hoofdstuk 2 en 3 door het college blijven art. 124
(indeplaatsstelling) en 268 (vernietiging) Gemeentewet buiten toepassing. -/
@[artikel "4.1" 2]
def art4_1_lid2_gemeentewetBuitenToepassing : List Nat := [124, 268]

/-- Art. 4.1 lid 2: is het interbestuurlijk toezicht van de Gemeentewet van toepassing? -/
@[artikel "4.1" 2]
def art4_1_lid2_gemeentewetToezicht (artikel : Nat) (uitvoeringH2ofH3 : Bool) : Bool :=
  !(uitvoeringH2ofH3 && art4_1_lid2_gemeentewetBuitenToepassing.contains artikel)

/-- **De Kroon kan een besluit over een inschrijving niet vernietigen, een ander besluit van het college wel.** Hetzelfde geldt voor ingrijpen bij verwaarlozing van de taak; ander toezicht
uit de Gemeentewet blijft. -/
theorem art4_1_geenVernietiging (h : Bool) : art4_1_lid2_gemeentewetToezicht 268 h = !h ∧ art4_1_lid2_gemeentewetToezicht 124 h = !h ∧
    art4_1_lid2_gemeentewetToezicht 169 h = true := by cases h <;> decide

/-- Art. 4.2: het college wijst toezichthouders aan voor de plichten van de burger (hoofdstuk 2,
afdeling 1, § 5: art. 2.38–2.52). -/
@[artikel "4.2"]
def art4_2_aanwijzer : Orgaan := college

/-- De artikelen van § 5 (art. 2.38–2.52), waarop het toezicht van art. 4.2 ziet. -/
@[artikel "4.2"]
def art4_2_toezichtOp : List String :=
  ["2.38", "2.39", "2.40", "2.41", "2.42", "2.43", "2.44", "2.45", "2.46", "2.47", "2.48",
   "2.49", "2.50", "2.51", "2.52"]

/-- Art. 4.3: de zelfevaluatie (periodiek onderzoek) en aan wie het uittreksel gaat. Het college
stuurt het naar de Autoriteit persoonsgegevens (lid 2) en Onze Minister (lid 4); Onze Minister
doet het onderzoek voor de centrale voorzieningen en stuurt naar de AP (lid 3). -/
@[artikel "4.3"]
def art4_3_uittrekselNaar : Orgaan → List Orgaan
  | .gemeente .college => [.autoriteitPersoonsgegevens, .onzeMinister]
  | .onzeMinister => [.autoriteitPersoonsgegevens]
  | _ => []

/-- **De Autoriteit persoonsgegevens krijgt altijd een uittreksel, de minister alleen van de gemeenten.** -/
theorem art4_3_autoriteit : (art4_3_uittrekselNaar college).contains .autoriteitPersoonsgegevens = true ∧
    (art4_3_uittrekselNaar .onzeMinister).contains .autoriteitPersoonsgegevens = true ∧ (art4_3_uittrekselNaar college).contains .onzeMinister = true ∧
    art4_3_uittrekselNaar .griffier = [] := by decide

/-- De plaatsen waar persoonsgegevens over een ingeschrevene staan. -/
@[artikel "4.3a"]
inductive Register where
  /-- De centrale voorzieningen van de basisregistratie. -/
  | centraal
  /-- De verstrekkingenvoorziening voor de eilanden (art. 3a Wet basisadministraties persoonsgegevens BES). -/
  | verstrekkingenvoorziening
  deriving DecidableEq, Repr

/-- Art. 4.3a lid 1: Onze Minister onderzoekt periodiek of deze twee met elkaar overeenstemmen. -/
@[artikel "4.3a" 1]
def art4_3a_lid1_onderzocht : List Register := [.centraal, .verstrekkingenvoorziening]

vereist WetBasisadministratiesPersoonsgegevensBES art "3a" voor art4_3a_lid1_onderzocht omdat "de verstrekkingenvoorziening"

/-- Wie na het onderzoek inlichtingen kan krijgen. -/
@[artikel "4.3a" 2]
inductive OntvangerInlichtingen where
  | college
  | bestuurscollege
  deriving DecidableEq, Repr

/-- Art. 4.3a lid 2: het college of bestuurscollege dat er belang bij heeft, krijgt zo spoedig mogelijk de inlichtingen. -/
@[artikel "4.3a" 2]
def art4_3a_lid2_inlichten (vorm : Inschrijvingsvorm) : Option OntvangerInlichtingen :=
  match vorm with
  | .ingezetene => some .college
  | .openbaarLichaam => some .bestuurscollege
  | .nietIngezetene => none

/-- **Een fout over een eilander wordt op het eiland hersteld.** Onze Minister is verantwoordelijk voor de bijhouding (art. 1.4 lid 2), maar neemt de gegevens over
van het bestuurscollege (art. 2.85 lid 1). -/
theorem art4_3a_lid2_eiland :
    art1_4_verantwoordelijke Inschrijvingsvorm.openbaarLichaam.bijhouding = .onzeMinister ∧
      art4_3a_lid2_inlichten .openbaarLichaam = some .bestuurscollege := ⟨rfl, rfl⟩

/-! ## Afdeling 2: overgangsbepalingen -/

/-- De oude registers uit het Besluit bevolkingsboekhouding. -/
inductive OudRegister where
  /-- Art. 4.4: het gemeentelijke persoonsregister. -/
  | persoonsregister
  /-- Art. 4.5: het persoonskaartenarchief. -/
  | persoonskaartenarchief
  /-- Art. 4.5: het schakelregister. -/
  | schakelregister
  /-- Art. 4.7: het centraal archief van overledenen. -/
  | archiefOverledenen
  deriving DecidableEq, Repr

/-- Art. 4.4 lid 1, 4.5 lid 1–2 en 4.7 lid 2: wie verantwoordelijk is. Onze Minister kan het
persoonskaartenarchief en het schakelregister overdragen aan een college dat instemt. -/
@[artikel "4.4"]
def art4_4_verantwoordelijke (r : OudRegister) (overgedragenMetInstemming : Bool) : Orgaan :=
  match r with
  | .persoonsregister => college
  | .persoonskaartenarchief | .schakelregister =>
    if overgedragenMetInstemming then college else .onzeMinister
  | .archiefOverledenen => .onzeMinister

/-- Art. 4.4 lid 3: wat uit het persoonsregister mag worden verstrekt. -/
@[artikel "4.4" 3]
inductive Art4_4_Gegeven where
  /-- a: gegevens als bedoeld in art. 2.7. -/
  | art2_7
  /-- b: vak 23 van de persoonskaart. -/
  | vak23
  | ander
  deriving DecidableEq, Repr

@[artikel "4.4" 3]
def art4_4_lid3_verstrekbaar : Art4_4_Gegeven → Bool
  | .ander => false
  | _ => true

/-- Art. 4.4 lid 4 en 4.5 lid 3–4: hoofdstuk 3 geldt voor de oude registers, behalve de
systematische verstrekking (art. 3.1–3.3). -/
@[artikel "4.4" 4]
def art4_4_lid4_grondslagMogelijk (g : Verstrekkingsgrond) : Bool :=
  match g with
  | .art3_2 | .art3_3 => false
  | _ => true

/-- **Oude kaarten gaan nooit in een vaste stroom mee**, en alleen met de gegevens die nu ook in de registratie staan, plus vak 23. -/
theorem art4_4_geenVasteStroom (g : Verstrekkingsgrond) : (art4_4_lid4_grondslagMogelijk g = false ↔ g = .art3_2 ∨ g = .art3_3) ∧
    art4_4_lid3_verstrekbaar .ander = false ∧ art4_4_lid3_verstrekbaar .vak23 = true := by cases g <;> decide

/-- Bevinding: art. 4.5 lid 4 verklaart voor het schakelregister art. 4.4 lid 2, 4 en 5 van
overeenkomstige toepassing, maar niet lid 3. De beperking van wat mag worden verstrekt (alleen
gegevens als bedoeld in art. 2.7 en vak 23) geldt dus niet voor het schakelregister; voor het
persoonskaartenarchief (lid 3) wel. -/
@[artikel "4.5"]
def art4_5_lid3beperking : OudRegister → Bool
  | .persoonsregister | .persoonskaartenarchief => true
  | .schakelregister | .archiefOverledenen => false

theorem art4_5_schakelregisterZonderLid3 : art4_5_lid3beperking .schakelregister = false := rfl

/-- Art. 4.8: heffingen bij verstrekking uit de oude registers, "voor zover Onze Minister verantwoordelijk is" (lid 1), alleen bij
verstrekking aan derden (niet via art. 3.3) of aan de betrokkene zelf (lid 2). -/
@[artikel "4.8" 1, artikel "4.8" 2]
def art4_8_heffingMogelijk (r : OudRegister) (overgedragen aanDerde viaArt3_3 aanBetrokkene : Bool) : Bool :=
  art4_4_verantwoordelijke r overgedragen == .onzeMinister && ((aanDerde && !viaArt3_3) || aanBetrokkene)

/-- **Is het kaartenarchief aan een gemeente overgedragen, dan heft de minister er niets meer voor.** Voor het archief van overledenen, dat niet kan worden overgedragen, blijft dat mogelijk.
Een overheidsorgaan betaalt nooit. -/
theorem art4_8_naOverdracht (o d v b : Bool) : art4_8_heffingMogelijk .persoonskaartenarchief true d v b = false ∧
    art4_8_heffingMogelijk .schakelregister false true false false = true ∧ art4_8_heffingMogelijk .archiefOverledenen o true false false = true ∧
    art4_8_heffingMogelijk .archiefOverledenen o true true false = false ∧ art4_8_heffingMogelijk .archiefOverledenen o false v true = true ∧
    art4_8_heffingMogelijk .persoonsregister o d v b = false ∧ art4_8_heffingMogelijk .archiefOverledenen o false v false = false := by
  cases o <;> cases d <;> cases v <;> cases b <;> decide

/-- Art. 4.9 lid 1, 2 en 3: de data die bij koninklijk besluit worden bepaald, voor elke groep een eigen. `none`: nog niet bepaald. -/
@[artikel "4.9" 1, artikel "4.9" 2, artikel "4.9" 3]
structure Art4_9_Data where
  ingezetenen : Option Dag := none
  nietIngezetenen : Option Dag := none
  openbaarLichaam : Option Dag := none
  deriving DecidableEq, Repr

/-- De datum voor een groep. -/
def Art4_9_Data.voor (d : Art4_9_Data) : Inschrijvingsvorm → Option Dag
  | .ingezetene => d.ingezetenen
  | .nietIngezetene => d.nietIngezetenen
  | .openbaarLichaam => d.openbaarLichaam

/-- Art. 4.9 lid 1–3: naast het burgerservicenummer wordt tot die datum ook het administratienummer (A-nummer) opgenomen. -/
@[artikel "4.9" 1, artikel "4.9" 2, artikel "4.9" 3]
def art4_9_opnemen (d : Art4_9_Data) (v : Inschrijvingsvorm) (op : Dag) : Bool := (d.voor v).all fun e => decide (op < e)

/-- Art. 4.9 lid 4: "tot de laatste van de in de aanhef van het eerste en tweede lid bedoelde data". Lid 3 telt niet mee. -/
@[artikel "4.9" 4]
def art4_9_lid4_voorEinddatum (d : Art4_9_Data) (op : Dag) : Bool :=
  art4_9_opnemen d .ingezetene op || art4_9_opnemen d .nietIngezetene op

/-- Art. 4.9 lid 5, 6 en 7: overheidsorganen mogen het A-nummer gebruiken, derden alleen voor een juiste verstrekking, en na de einddatum niemand. -/
@[artikel "4.9" 5, artikel "4.9" 6, artikel "4.9" 7]
def art4_9_aNummerGebruik (d : Art4_9_Data) (op : Dag) (overheidsorgaan nodigVoorJuisteVerstrekking : Bool) : Bool :=
  art4_9_lid4_voorEinddatum d op && (overheidsorgaan || nodigVoorJuisteVerstrekking)

/-- Zolang er geen data zijn bepaald, mag het A-nummer worden gebruikt. -/
theorem art4_9_zonderBesluit (op : Dag) : art4_9_aNummerGebruik {} op true false = true := rfl

/-- **Bevinding: lid 4 vergeet de eilanden.** Lid 3 kwam er op 11 november 2025 bij, maar lid 4 rekent alleen met de data van lid 1 en 2. Komt de datum voor de
openbare lichamen later, dan wordt het A-nummer van een eilander nog opgenomen terwijl niemand het mag gebruiken. -/
theorem art4_9_lid4_lid3Ontbreekt :
    let d : Art4_9_Data := { ingezetenen := some 10, nietIngezetenen := some 10, openbaarLichaam := some 20 }
    art4_9_opnemen d .openbaarLichaam 15 = true ∧ ∀ o n, art4_9_aNummerGebruik d 15 o n = false := by decide

/-- Art. 4.10: oude autorisatiebesluiten onder de Wet GBA (art. 91 lid 1 en 99 lid 7) gelden als
besluiten op grond van art. 3.2 en 3.3. -/
@[artikel "4.10"]
def art4_10_nieuweGrond : Nat → Option Verstrekkingsgrond
  | 91 => some .art3_2
  | 99 => some .art3_3
  | _ => none

/-- Art. 4.11: een persoonslijst onder de Wet GBA is een persoonslijst in de zin van art. 1.1
onder c. -/
@[artikel "4.11"]
def art4_11_persoonslijstGeldt : Bool := true

/-- Art. 4.13: tot een KB-tijdstip doet de voormalige bijhoudingsgemeente opgave aan Onze
Minister van gegevens over vertrokken ingezetenen (art. 2.1 lid 3), behalve na overlijden als
ingezetene. -/
@[artikel "4.13"]
def art4_13_opgave (geval2_1_lid3 ingezeteneBijOverlijden voorKbTijdstip : Bool) : Bool :=
  geval2_1_lid3 && !ingezeteneBijOverlijden && voorKbTijdstip

/-- **Voor een oud-inwoner stuurt de oude gemeente nog door wat in zijn tijd gebeurde**, maar niet als hij als inwoner overleed; dan houdt zij het zelf bij. -/
theorem art4_13_oudInwoner : art4_13_opgave true false true = true ∧ art4_13_opgave true true true = false ∧ art4_13_opgave false false true = false ∧
    art4_13_opgave true false false = false := by decide

/-- Art. 4.15 lid 3 en 4.16 lid 3: onderwerpen waarover de AMvB bij de overgang van GBA naar BRP
mag afwijken van hoofdstuk 2 en 3. -/
@[artikel "4.15"]
inductive Art4_15_Afwijking where
  | conversie
  | verzoekenArt2_53
  | verzoekArt2_59
  | verstrekkingArt3_5_3_6
  | verzoekenArt3_19
  | overig
  deriving DecidableEq, Repr

/-! ## Afdeling 2a: experimenten -/

/-- Art. 4.16a lid 1: de doelen waarvoor bij wijze van experiment kan worden afgeweken. -/
@[artikel "4.16a" 1]
inductive Art4_16a_Oogmerk where
  | rechtenUitbreiden
  | bijhoudingBeperken
  | lastenVerlichten
  | nietIngezetenenUitbreiden
  | contactgegevensOfTweedeAdres
  | informerenOverInschrijvingenOpAdres
  deriving DecidableEq, Repr

/-- De onderdelen van de wet waarvan een experiment mag afwijken (lid 2). -/
@[artikel "4.16a"]
inductive Art4_16a_Onderdeel where
  | h1Paragraaf4
  | h2Afd1Paragraaf2tot6
  | h2Afd2
  /-- Sinds 11 november 2025: de ingezetenen van een openbaar lichaam. -/
  | h2Afd3
  | h3
  /-- Alle andere bepalingen. -/
  | ander
  deriving DecidableEq, Repr

/-- Feiten bij een experiment-AMvB. -/
@[artikel "4.16a"]
structure Art4_16a_Experiment where
  oogmerk : Art4_16a_Oogmerk
  afwijkingen : List Art4_16a_Onderdeel
  duurJaren : Nat
  /-- Lid 2: bij afwijking van waarborgen een gelijkwaardig alternatief voor de AVG-rechten
  (art. 13–17) en de Awb-rechtsbescherming (art. 2.60, 3.18, 3.24). -/
  gelijkwaardigAlternatief : Bool
  /-- Lid 3: voorhang van vier weken. -/
  voorhangDagen : Nat
  deriving DecidableEq, Repr

/-- Art. 4.16a lid 1–3: het experiment is toegestaan. -/
@[artikel "4.16a" 1]
def Art4_16a_Experiment.toegestaan (e : Art4_16a_Experiment) : Bool :=
  decide (e.duurJaren ≤ 4) && !e.afwijkingen.contains .ander && e.gelijkwaardigAlternatief &&
    decide (WetBasisregistratiePersonen.voorhangDagen ≤ e.voorhangDagen)

/-- Een experiment mag de regels voor elke groep ingeschrevenen raken, maar niet die over toezicht. -/
theorem art4_16a_afdelingen (o : Art4_16a_Oogmerk) (a : Art4_16a_Onderdeel) :
    (Art4_16a_Experiment.toegestaan ⟨o, [a], 4, true, voorhangDagen⟩) = true ↔ a ≠ .ander := by cases a <;> simp [Art4_16a_Experiment.toegestaan]

/-- Art. 4.16a lid 4: het verslag aan de Staten-Generaal komt ten minste drie maanden voor het
einde van het experiment; lid 5: niet nodig als er al een wetsvoorstel is ingediend. Dan kan de
duur worden verlengd tot de wet in werking treedt of het voorstel vervalt. -/
@[artikel "4.16a" 4]
def art4_16a_verslagNodig (wetsvoorstelVoorEinde : Bool) : Bool := !wetsvoorstelVoorEinde

/-- Bevinding: art. 4.16a lid 5 laat verlenging van een experiment toe "zo nodig in afwijking van
de periode" van vier jaar, bij besluit van Onze Minister, zonder bovengrens. Zolang een
wetsvoorstel aanhangig is, kan een experiment dus onbeperkt duren. -/
theorem art4_16a_vierJaar :
    (Art4_16a_Experiment.toegestaan
      { oogmerk := .lastenVerlichten, afwijkingen := [.h3], duurJaren := 5,
        gelijkwaardigAlternatief := true, voorhangDagen := 28 }) = false := by decide

/-- **Een experiment van vier jaar mag, maar niet zonder vervanging van de rechten van de burger en niet achter de rug van de Kamers om.** -/
theorem art4_16a_waarborgen :
    let e : Art4_16a_Experiment := { oogmerk := .lastenVerlichten, afwijkingen := [.h3, .h2Afd2], duurJaren := 4, gelijkwaardigAlternatief := true, voorhangDagen := 28 }
    e.toegestaan = true ∧ ({ e with gelijkwaardigAlternatief := false } : Art4_16a_Experiment).toegestaan = false ∧
    ({ e with voorhangDagen := 27 } : Art4_16a_Experiment).toegestaan = false ∧
    ({ e with afwijkingen := [.h3, .ander] } : Art4_16a_Experiment).toegestaan = false := by decide

/-! ## Overige overgangsbepalingen -/

/-- Art. 4.6: bij inschrijving van iemand met een persoonskaart in het archief verstrekt Onze
Minister (of het college waaraan de verantwoordelijkheid is overgedragen) de gegevens van die
kaart aan het inschrijvende college; zij blijven daar berusten (art. 4.4 van overeenkomstige
toepassing). -/
@[artikel "4.6"]
def art4_6_verstrekker (overgedragen : Bool) : Orgaan :=
  art4_4_verantwoordelijke .persoonskaartenarchief overgedragen

/-- Art. 4.7: er is een centraal archief van overledenen; Onze Minister is verantwoordelijk en
treft een regeling ter bescherming van de persoonlijke levenssfeer. -/
@[artikel "4.7"]
def art4_7_verantwoordelijke : Orgaan := art4_4_verantwoordelijke .archiefOverledenen false

/-- **Na de overdracht geeft de gemeente de oude kaart door, voor die tijd de minister** (art. 4.5 lid 2 en 4.6). Het archief van overledenen blijft altijd bij de minister. -/
theorem art4_6_overdracht (b : Bool) : art4_6_verstrekker true = college ∧ art4_6_verstrekker false = .onzeMinister ∧ art4_7_verantwoordelijke = .onzeMinister ∧
    art4_4_verantwoordelijke .persoonsregister b = college ∧ art4_4_verantwoordelijke .archiefOverledenen b = art4_7_verantwoordelijke := by
  cases b <;> decide

/-- Art. 4.12: de AMvB regelt verwijdering en vernietiging van een vreemde nationaliteit naast
het Nederlanderschap, ook in afwijking van art. 2.7 en 2.69. Het gaat om gegevens van vóór de
regel van art. 2.7 lid 1 onder a, 5°. -/
@[artikel "4.12"]
def art4_12_teVerwijderen (nederlander : Bool) (vreemd : List String) : List String :=
  if nederlander then vreemd else []

/-- Wat art. 4.12 verwijdert, is precies wat art. 2.7 niet (meer) zou opnemen. -/
theorem art4_12_art2_7 (n : Bool) (v : List String) :
    art4_12_teVerwijderen n v ++ art2_7_nationaliteitenOpnemen n v = v := by
  cases n <;> simp [art4_12_teVerwijderen, art2_7_nationaliteitenOpnemen]

/-- Art. 4.14 is vervallen. -/
def art4_14_vervallen : Bool := true

/-- Art. 4.16: ontvangers van systematische verstrekkingen gebruiken de oude (GBA) of de nieuwe
berichtuitwisseling; de overgang per orgaan, derde of groep, ook per organisatieonderdeel of
soort verstrekking (lid 2). -/
@[artikel "4.16"]
inductive Art4_16_Berichtuitwisseling where
  | oud
  | nieuw
  deriving DecidableEq, Repr

/-- Art. 4.15 lid 1: idem voor de gemeentelijke voorziening. -/
@[artikel "4.15" 1]
abbrev Art4_15_Voorziening := Art4_16_Berichtuitwisseling

end Wetgeving.WetBasisregistratiePersonen
