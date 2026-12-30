import Basis.Verwijzing
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.Inschrijving

/-!
# Wet BRP, hoofdstuk 2, afdeling 1, § 4 en § 4a: verplichtingen van overheidsorganen en
ondersteuning bij adresonderzoek (art. 2.27–2.37g)

Bron: BWBR0033715, toestand 1 oktober 2026 (zie `H01/Algemeen.lean`).

De paragraaf bestaat vooral uit mededelingsplichten: wie meldt wat aan welk college. Die staan
in één tabel (`art2_27_37_mededelingen`). Paragraaf 4a (de Landelijke Aanpak Adreskwaliteit)
legt grenzen aan de gegevensverwerking door Onze Minister.
-/

namespace Wetgeving.WetBasisregistratiePersonen

/-! ## § 4. Art. 2.27–2.37: mededelingsplichten -/

/-- Wanneer een mededeling moet worden gedaan. -/
inductive Spoed where
  | terstond
  | zoSpoedigMogelijk
  /-- Geen termijn genoemd. -/
  | zonderTermijn
  deriving DecidableEq, Repr

/-- Aan welk college de mededeling gaat. -/
inductive Geadresseerde where
  /-- Het eigen college van de ambtenaar van de burgerlijke stand. -/
  | eigenCollege
  | collegeBijhoudingsgemeente
  /-- Art. 2.35: het college van een andere gemeente. -/
  | collegeAndereGemeente
  /-- Art. 2.35 lid 3: een college dat er belang bij heeft. -/
  | belanghebbendCollege
  deriving DecidableEq, Repr

/-- Een mededelingsplicht. -/
structure Mededelingsplicht where
  artikel : String
  van : Orgaan
  aan : Geadresseerde
  onderwerp : String
  spoed : Spoed
  deriving DecidableEq, Repr

/-- Art. 2.27–2.35: de mededelingsplichten die de wet zelf oplegt (art. 2.31, 2.33, 2.36 en 2.37
laten dat aan een AMvB). -/
@[artikel "2.27", artikel "2.37"]
def art2_27_37_mededelingen : List Mededelingsplicht := [
  ⟨"2.27 lid 1", .ambtenaarBurgerlijkeStand, .eigenCollege,
    "feit in de registers van de burgerlijke stand", .terstond⟩,
  ⟨"2.27 lid 2", .ambtenaarBurgerlijkeStand, .eigenCollege,
    "kennisgeving krachtens verdrag", .terstond⟩,
  ⟨"2.27 lid 3", .ambtenaarBurgerlijkeStand, .eigenCollege,
    "inlichtingen op verzoek", .zoSpoedigMogelijk⟩,
  ⟨"2.27 lid 4", .ambtenaarBurgerlijkeStand, .eigenCollege,
    "afschrift besluit art. 1:20e BW zonder akte ('s-Gravenhage)", .zonderTermijn⟩,
  ⟨"2.28 lid 1–2", .griffier, .collegeBijhoudingsgemeente,
    "curatele, vernietiging en beëindiging", .zonderTermijn⟩,
  ⟨"2.28 lid 3–4", .griffier, .collegeBijhoudingsgemeente,
    "rechtsfeit gezag over een minderjarige", .zonderTermijn⟩,
  ⟨"2.29 lid 1", .ministerJenV, .collegeBijhoudingsgemeente,
    "verkrijging of verlies Nederlanderschap", .zonderTermijn⟩,
  ⟨"2.29 lid 3", .griffier, .collegeBijhoudingsgemeente,
    "uitspraak vaststelling (niet-)Nederlanderschap", .zonderTermijn⟩,
  ⟨"2.30", .ministerJenV, .collegeBijhoudingsgemeente,
    "verblijfsrecht van de vreemdeling", .zonderTermijn⟩,
  ⟨"2.32", .griffier, .collegeBijhoudingsgemeente,
    "uitspraak art. 1:9 BW (onbevoegd tot naamgebruik)", .zonderTermijn⟩,
  ⟨"2.34 lid 1", .bestuursorgaan, .collegeBijhoudingsgemeente,
    "gerede twijfel over een authentiek gegeven (terugmelding)", .zonderTermijn⟩,
  ⟨"2.35 lid 1", college, .collegeAndereGemeente,
    "gegevens van de burgerlijke stand voor een andere gemeente", .terstond⟩,
  ⟨"2.35 lid 2", college, .collegeAndereGemeente,
    "kennisgeving krachtens verdrag voor een andere gemeente", .terstond⟩,
  ⟨"2.35 lid 3", .onzeMinister, .belanghebbendCollege,
    "inlichtingen voor de taak", .zoSpoedigMogelijk⟩,
  ⟨"2.35 lid 3", college, .belanghebbendCollege,
    "inlichtingen voor de taak", .zoSpoedigMogelijk⟩ ]

/-- Art. 2.29 lid 2: de mededeling van de Minister van JenV blijft achterwege als art. 2.14 lid 3
geldt (uitreiking of afstand in een gemeente). -/
@[artikel "2.29" 2]
def art2_29_lid2_mededelingNodig (art2_14_lid3 : Bool) : Bool := !art2_14_lid3

/-- **De minister hoeft niet te melden wat de gemeente zelf al uitreikte.** Komt het gegeven over het Nederlanderschap uit de uitreiking in een gemeente (art. 2.14 lid 3), dan
vervalt zijn mededeling; komt het uit het register, dan niet. -/
theorem art2_29_art2_14 (r u : Bool) : art2_29_lid2_mededelingNodig (art2_14_bron r u == some .uitreikingOfMededelingGemeente) = !u ∧
    (art2_14_bron r u = some .registerRWN ↔ r = true ∧ u = false) := by cases r <;> cases u <;> decide

/-- Art. 2.34 lid 1 en 2: terugmeldplicht. Bij authentieke gegevens altijd; bij andere gegevens
alleen voor bestuursorganen die Onze Minister (lid 2) of het college voor eigen organen (lid 4)
daartoe heeft aangewezen. -/
@[artikel "2.34"]
def art2_34_terugmeldplicht (geredeTwijfel authentiek aangewezenVoorOverige : Bool) : Bool :=
  geredeTwijfel && (authentiek || aangewezenVoorOverige)

/-- Art. 2.34 lid 5: gaat het om een gegeven dat uit een andere registratie is overgenomen, dan
stuurt het college de melding door naar de verantwoordelijke van die registratie. -/
@[artikel "2.34" 5]
def art2_34_lid5_doorsturen (overgenomenUitAndereRegistratie : Bool) : Bool :=
  overgenomenUitAndereRegistratie

/-- Gerede twijfel over een authentiek gegeven moet worden gemeld, ook zonder aanwijzing. -/
theorem art2_34_authentiekAltijd (a : Bool) : art2_34_terugmeldplicht true true a = true := rfl

/-- **Zonder gerede twijfel geen melding, en over andere gegevens alleen wie is aangewezen.** -/
theorem art2_34_anderGegeven (g a : Bool) : art2_34_terugmeldplicht g false a = (g && a) ∧ art2_34_terugmeldplicht false g a = false := by
  cases g <;> cases a <;> decide

/-! ## § 4a. Art. 2.37a–2.37g: ondersteuning bij adresonderzoek -/

/-- Soorten gegevens die bij de ondersteuning ter sprake komen. -/
@[artikel "2.37"]
inductive Art2_37_Gegevenssoort where
  | adres
  | gezondheid
  | nationaliteit
  | geboorteplaats
  /-- Een gegeven afgeleid van nationaliteit of geboorteplaats. -/
  | afgeleidVanNationaliteitOfGeboorteplaats
  | overig
  deriving DecidableEq, Repr

/-- Art. 2.37a lid 3: deze gegevens mag Onze Minister niet verwerken voor zover dat leidt tot
discriminatoire selectie van personen. -/
@[artikel "2.37a" 3]
def Art2_37_Gegevenssoort.discriminatiegevoelig : Art2_37_Gegevenssoort → Bool
  | .nationaliteit | .geboorteplaats | .afgeleidVanNationaliteitOfGeboorteplaats => true
  | _ => false

/-- Art. 2.37a lid 2 en 3: mag Onze Minister dit gegeven verwerken voor de ondersteuning? Lid 2
staat bijzondere persoonsgegevens alleen toe voor zover het om gezondheid gaat; lid 3 verbiedt de
verwerking die tot discriminatoire selectie leidt. -/
@[artikel "2.37a"]
def art2_37a_verwerkingToegestaan (s : Art2_37_Gegevenssoort) (bijzonderPersoonsgegeven
    leidtTotDiscriminatoireSelectie : Bool) : Bool :=
  (!bijzonderPersoonsgegeven || s == .gezondheid) &&
    !(s.discriminatiegevoelig && leidtTotDiscriminatoireSelectie)

/-- Nationaliteit mag niet worden gebruikt als het tot discriminatoire selectie leidt, wat de
andere omstandigheden ook zijn. -/
theorem art2_37a_lid3_nationaliteit (b : Bool) :
    art2_37a_verwerkingToegestaan .nationaliteit b true = false := by
  cases b <;> rfl

/-- Bevinding: lid 3 verbiedt nationaliteit, geboorteplaats en afgeleide gegevens alleen "voor
zover die verwerking discriminatoire selectie van personen tot gevolg heeft". Andere gegevens die
tot discriminatoire selectie leiden (bijvoorbeeld een postcode als stand-in voor afkomst) vallen
niet onder lid 3; daarvoor gelden alleen de algemene regels (art. 2.37c lid 3, 2.37g, AVG). -/
theorem art2_37a_lid3_alleenGenoemdeGegevens :
    art2_37a_verwerkingToegestaan .adres false true = true := rfl

/-- **Van de bijzondere gegevens mag alleen gezondheid worden gebruikt.** Nationaliteit mag wel, zolang zij niet tot discriminatoire selectie leidt en geen bijzonder gegeven is. -/
theorem art2_37a_lid2_gezondheid (s : Art2_37_Gegevenssoort) : (art2_37a_verwerkingToegestaan s true false = true ↔ s = .gezondheid) ∧
    art2_37a_verwerkingToegestaan s false false = true := by cases s <;> decide

/-- Art. 2.37b: wie aan Onze Minister mag melden (in plaats van aan het college). -/
@[artikel "2.37b"]
inductive Art2_37b_Melder where
  /-- Lid 1: een bij ministeriële regeling aangewezen bestuursorgaan. -/
  | aangewezenBestuursorgaan
  /-- Lid 3: een aangewezen derde die op grond van art. 3.3 gegevens krijgt. -/
  | aangewezenDerdeArt3_3
  deriving DecidableEq, Repr

/-- Art. 2.37b lid 1: waarover de melding gaat. -/
@[artikel "2.37b" 1]
inductive Art2_37b_Onderwerp where
  | twijfelAdres
  | ontbrekendAdres
  | briefadres
  deriving DecidableEq, Repr

/-- Art. 2.37c lid 1: de gegevens die Onze Minister mag verwerken. -/
@[artikel "2.37c" 1]
inductive Art2_37c_Bron where
  /-- a: de centrale voorziening voor systematische verstrekking. -/
  | centraleVoorziening
  /-- b: meldingen van aangewezen bestuursorganen en derden (art. 2.37b). -/
  | meldingen
  /-- c: andere bij AMvB bepaalde gegevens. -/
  | amvb
  /-- Art. 2.37e lid 2: teruggekoppelde resultaten. -/
  | terugkoppeling
  deriving DecidableEq, Repr

/-- Feiten over een analyse door Onze Minister (art. 2.37c lid 2–3, 2.37g). -/
@[artikel "2.37"]
structure Art2_37_Analyse where
  bronnen : List Art2_37c_Bron
  /-- Lid 2: analyse aan de hand van profielen of patronen. -/
  profielen : Bool
  /-- Lid 3: passende maatregelen voor menselijke controle bij de ontwikkeling van profielen. -/
  menselijkeTussenkomstBijOntwikkeling : Bool
  gegevens : List Art2_37_Gegevenssoort
  leidtTotDiscriminatoireSelectie : Bool
  deriving DecidableEq, Repr

/-- Art. 2.37a lid 3 en art. 2.37c lid 3: de analyse is rechtmatig. -/
@[artikel "2.37a" 3]
def Art2_37_Analyse.rechtmatig (a : Art2_37_Analyse) : Bool :=
  (!a.profielen || a.menselijkeTussenkomstBijOntwikkeling) &&
    a.gegevens.all (fun s => !(s.discriminatiegevoelig && a.leidtTotDiscriminatoireSelectie))

/-- **Een profiel zonder mens erbij mag niet, en geboorteplaats erin mag niet als dat tot discriminatie leidt.** Zonder profiel hoeft er geen mens mee te kijken bij de
ontwikkeling. -/
theorem art2_37_profiel :
    let a : Art2_37_Analyse := { bronnen := [.meldingen], profielen := true, menselijkeTussenkomstBijOntwikkeling := true, gegevens := [.adres, .geboorteplaats],
                                 leidtTotDiscriminatoireSelectie := false }
    a.rechtmatig = true ∧ ({ a with menselijkeTussenkomstBijOntwikkeling := false } : Art2_37_Analyse).rechtmatig = false ∧
    ({ a with menselijkeTussenkomstBijOntwikkeling := false, profielen := false } : Art2_37_Analyse).rechtmatig = true ∧
    ({ a with leidtTotDiscriminatoireSelectie := true } : Art2_37_Analyse).rechtmatig = false ∧
    ({ a with leidtTotDiscriminatoireSelectie := true, gegevens := [.adres] } : Art2_37_Analyse).rechtmatig = true := by decide

/-- Art. 2.37d: Onze Minister deelt resultaten mee aan het college van de gemeente waar de persoon
mogelijk moet worden ingeschreven, of aan de bijhoudingsgemeente, met de redenen (lid 2). -/
@[artikel "2.37d"]
def art2_37d_ontvanger (alIngezetene : Bool) : Geadresseerde :=
  if alIngezetene then .collegeBijhoudingsgemeente else .collegeAndereGemeente

/-- Art. 2.37e lid 1: wat het college terugkoppelt aan Onze Minister. -/
@[artikel "2.37e" 1]
inductive Art2_37e_Terugkoppeling where
  /-- Of de melding heeft geleid tot opneming, verbetering, aanvulling of verwijdering, of tot
  een aantekening van onderzoek (art. 2.26). Binnen een AMvB-termijn. -/
  | aanleiding
  /-- De resultaten van het onderzoek, zo spoedig mogelijk, uiterlijk binnen een AMvB-termijn. -/
  | resultaten
  deriving DecidableEq, Repr

/-- Art. 2.37e lid 3: Onze Minister mag de resultaten doorgeven aan de melder. -/
@[artikel "2.37e" 3]
def art2_37e_lid3_doorgevenAan : Art2_37b_Melder → Bool := fun _ => true

/-- Art. 2.37g: bij een onderzoek naar aanleiding van een mededeling van Onze Minister heeft de
betrokkene ten minste recht op voorafgaande menselijke controle. -/
@[artikel "2.37g"]
def art2_37g_onderzoekZorgvuldig (passendeMaatregelen voorafgaandeMenselijkeControle : Bool) :
    Bool :=
  passendeMaatregelen && voorafgaandeMenselijkeControle

/-- **De mens komt twee keer langs**: bij het maken van het profiel (art. 2.37c lid 3) en voordat de gemeente iemand onderzoekt (art. 2.37g). Het een vervangt het ander niet. -/
theorem art2_37g_menselijkeControle (p : Bool) : art2_37g_onderzoekZorgvuldig p false = false ∧ art2_37g_onderzoekZorgvuldig p true = p := by
  cases p <;> decide

/-- Art. 2.37c lid 5 en 2.37f lid 2: voorhang van vier weken bij beide kamers. -/
@[artikel "2.37c"]
def art2_37c_voorhangDagen : Nat := weken 4

/-! ## Opvragen per artikel -/

/-- De mededelingsplichten van een artikel (op het artikelnummer aan het begin). -/
def mededelingenVan (art : String) : List Mededelingsplicht :=
  art2_27_37_mededelingen.filter (fun m => m.artikel.startsWith art)

/-- Art. 2.28: de griffier meldt curatele en gezag. -/
@[artikel "2.28"]
def art2_28_mededelingen : List Mededelingsplicht := mededelingenVan "2.28"

/-- Art. 2.30: de Minister van JenV meldt het verblijfsrecht. -/
@[artikel "2.30"]
def art2_30_mededelingen : List Mededelingsplicht := mededelingenVan "2.30"

/-- Art. 2.32: de griffier zendt een uitspraak over naamgebruik (art. 1:9 BW). -/
@[artikel "2.32"]
def art2_32_mededelingen : List Mededelingsplicht := mededelingenVan "2.32"

/-- Art. 2.35: het college geeft gegevens door aan andere gemeenten; Onze Minister en colleges
verstrekken elkaar inlichtingen. -/
@[artikel "2.35"]
def art2_35_mededelingen : List Mededelingsplicht := mededelingenVan "2.35"

/-- **Griffiers en de minister van Justitie melden altijd aan de bijhoudingsgemeente; de burgerlijke stand alleen aan het eigen college**, dat het zo nodig doorgeeft (art. 2.35). -/
theorem art2_27_37_wieAanWie : art2_27_37_mededelingen.all (fun m =>
      (m.van != .griffier && m.van != .ministerJenV || m.aan == .collegeBijhoudingsgemeente) &&
      ((m.van == .ambtenaarBurgerlijkeStand) == (m.aan == .eigenCollege))) = true := by decide

/-- **Inlichtingen moeten de minister en de colleges elkaar allebei geven** (art. 2.35 lid 3). Doorgeven aan een andere gemeente gaat terstond. -/
theorem art2_35_overEnWeer : (art2_27_37_mededelingen.filter (·.aan == .belanghebbendCollege)).map (·.van) = [.onzeMinister, college] ∧
    (art2_27_37_mededelingen.filter (·.aan == .collegeAndereGemeente)).all (·.spoed == .terstond) = true := by decide

/-- Art. 2.31, 2.33, 2.36 en 2.37: plichten die pas bij AMvB ontstaan. -/
@[artikel "2.31", artikel "2.37"]
inductive Art2_31_37_Amvb where
  /-- Art. 2.31: het college zendt de korpschef (Vw 2000) een afschrift van een beslissing om een
  gegeven over een vreemdeling wegens strijd met de openbare orde (art. 2.10 lid 2) niet op te
  nemen. -/
  | art2_31_afschriftKorpschef
  /-- Art. 2.33: overheidsorganen melden dat art. 2.6 van toepassing is. -/
  | art2_33_meldingCategorieArt2_6
  /-- Art. 2.36: overheidsorganen leveren de gegevens voor de Kieswet, de Paspoortwet en de identiteitskaart aan. -/
  | art2_36_kieswetPaspoortwet
  /-- Art. 2.37: de wijze waarop aan de plichten van § 4 wordt voldaan. -/
  | art2_37_wijze
  deriving DecidableEq, Repr

@[artikel "2.31"]
def art2_31_regelgever : Orgaan := .kroon
@[artikel "2.33"]
def art2_33_regelgever : Orgaan := .kroon
@[artikel "2.36"]
def art2_36_regelgever : Orgaan := .kroon

/-- Art. 2.36: de gegevens die de AMvB overheidsorganen kan laten aanleveren (art. 2.7 lid 1 onder a, 11°, 12° en 13°). -/
@[artikel "2.36"]
def art2_36_gegevens : List Art2_7_AlgemeenGegeven := [.kieswet, .paspoortwet, .identiteitskaart]

/-- Het zijn precies de algemene gegevens die ook weer mogen verdwijnen. -/
theorem art2_36_art2_7 (g : Art2_7_AlgemeenGegeven) :
    art2_36_gegevens.contains g = art2_7_lid4_verwijderingBijAmvb (.algemeen g) := by cases g <;> decide

/-- Art. 2.37f lid 1: de AMvB bepaalt welke gegevens Onze Minister en het college elkaar bij de
ondersteuning verstrekken, en hoe; lid 2: met voorhang. -/
@[artikel "2.37f" 1]
inductive Art2_37f_Onderwerp where
  | gegevensMinisterAanCollege
  | gegevensCollegeAanMinister
  | wijzeVanVerstrekking
  deriving DecidableEq, Repr

@[artikel "2.37f"]
def art2_37f_voorhangDagen : Nat := art2_37c_voorhangDagen

end Wetgeving.WetBasisregistratiePersonen
