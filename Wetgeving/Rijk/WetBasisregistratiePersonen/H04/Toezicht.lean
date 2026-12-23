import Basis.Verwijzing
import Wetgeving.Rijk.WetBasisregistratiePersonen.H03.Verstrekking

/-!
# Wet BRP, hoofdstuk 4, afdeling 1, 2 en 2a: toezicht, overgangsbepalingen en experimenten
(art. 4.1–4.16a)

Bron: BWBR0033715, toestand 1 oktober 2023 (zie `H01/Algemeen.lean`). Art. 4.14 is vervallen.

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

/-- Bevinding: art. 4.5 lid 4 verklaart voor het schakelregister art. 4.4 lid 2, 4 en 5 van
overeenkomstige toepassing, maar niet lid 3. De beperking van wat mag worden verstrekt (alleen
gegevens als bedoeld in art. 2.7 en vak 23) geldt dus niet voor het schakelregister; voor het
persoonskaartenarchief (lid 3) wel. -/
@[artikel "4.5"]
def art4_5_lid3beperking : OudRegister → Bool
  | .persoonsregister | .persoonskaartenarchief => true
  | .schakelregister | .archiefOverledenen => false

theorem art4_5_schakelregisterZonderLid3 : art4_5_lid3beperking .schakelregister = false := rfl

/-- Art. 4.8: heffingen bij verstrekking uit de oude registers van Onze Minister alleen bij
verstrekking aan derden (niet via art. 3.3) of aan de betrokkene zelf. -/
@[artikel "4.8"]
def art4_8_heffingMogelijk (r : OudRegister) (aanDerde viaArt3_3 aanBetrokkene : Bool) : Bool :=
  r != .persoonsregister && ((aanDerde && !viaArt3_3) || aanBetrokkene)

/-- Art. 4.9: tot een bij KB te bepalen datum wordt naast het BSN het administratienummer
(A-nummer) opgenomen, en mogen overheidsorganen (lid 4) en derden (lid 5) het gebruiken. Daarna
niet meer (lid 6). -/
@[artikel "4.9"]
def art4_9_aNummerGebruik (voorEinddatum overheidsorgaan nodigVoorJuisteVerstrekking : Bool) :
    Bool :=
  voorEinddatum && (overheidsorgaan || nodigVoorJuisteVerstrekking)

/-- Na de einddatum mag niemand het A-nummer nog gebruiken (lid 6). -/
theorem art4_9_lid6_naEinddatum (a b : Bool) : art4_9_aNummerGebruik false a b = false := rfl

/-- Bevinding: art. 4.9 lid 1 en 2 spreken over personen ingeschreven "op grond van hoofdstuk 1,
afdeling 1, paragraaf 2" en "hoofdstuk 1, afdeling 2, paragraaf 2". Hoofdstuk 1 heeft geen
afdelingen; de inschrijving staat in hoofdstuk 2, afdeling 1, § 2 (ingezetenen) en afdeling 2, § 2
(niet-ingezetenen). Bedoeld is vermoedelijk hoofdstuk 2. Het model leest het zo. -/
@[artikel "4.9"]
def art4_9_verwijzing (lid : Nat) : String :=
  if lid = 1 then "hoofdstuk 2, afdeling 1, § 2 (art. 2.2–2.6)"
  else "hoofdstuk 2, afdeling 2, § 2 (art. 2.66–2.68)"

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
