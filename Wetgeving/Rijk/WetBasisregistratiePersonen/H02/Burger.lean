import Basis.Verwijzing
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.Inschrijving
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H01.Begrippen
import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten
import Wetgeving.Europa.AVG.H03.Inzage

/-!
# Wet BRP, hoofdstuk 2, afdeling 1, § 5 en § 6: verplichtingen en rechten van de burger
(art. 2.38–2.61)

Bron: BWBR0033715, toestand 1 oktober 2026 (zie `H01/Algemeen.lean`).

Keuzes:
* Termijnen zijn dagnummers. "Uiterlijk op de vijfde dag na X" is de dag `X + 5`; "niet eerder
  dan vier weken vóór X" is de dag `X - 28`. Of de Algemene termijnenwet de einddag verschuift
  (weekend, feestdag), laat de wet open; het model doet dat niet.
* Overtreding van deze plichten is beboetbaar volgens art. 4.17 (`H04/Slotbepalingen.lean`).
-/

namespace Wetgeving.WetBasisregistratiePersonen

/-! ## § 5. Art. 2.38–2.52: de verplichtingen van de burger -/

/-- Art. 2.38 lid 6: aangifte van verblijf en adres blijft achterwege. -/
@[artikel "2.38" 6]
structure Art2_38_Uitzondering where
  /-- a: verblijf begint door geboorte en inschrijving volgt op de geboorteakte (art. 2.3). -/
  geboorteMetAkte : Bool := false
  /-- b: categorie van art. 2.6. -/
  categorieArt2_6 : Bool := false
  /-- c: vreemdeling zonder rechtmatig verblijf. -/
  vreemdelingZonderRechtmatigVerblijf : Bool := false
  deriving DecidableEq, Repr

def Art2_38_Uitzondering.geldt (u : Art2_38_Uitzondering) : Bool :=
  u.geboorteMetAkte || u.categorieArt2_6 || u.vreemdelingZonderRechtmatigVerblijf

/-- Art. 2.38 lid 1 en 6: de aangifteplicht. -/
@[artikel "2.38"]
def art2_38_aangifteplicht (p : Perioden) (verwachteDagenInNederland : Nat)
    (u : Art2_38_Uitzondering) : Bool :=
  art2_4_verblijfsdrempel p verwachteDagenInNederland && !u.geldt

/-- **Wie vier maanden komt werken, hoeft zich niet te melden; wie 122 dagen blijft wel.** Elk van de drie uitzonderingen haalt de plicht weg. -/
theorem art2_38_wieMeldtZich : art2_38_aangifteplicht {} 122 {} = true ∧ art2_38_aangifteplicht {} 121 {} = false ∧
    art2_38_aangifteplicht {} 183 { geboorteMetAkte := true } = false ∧ art2_38_aangifteplicht {} 183 { categorieArt2_6 := true } = false ∧
    art2_38_aangifteplicht {} 183 { vreemdelingZonderRechtmatigVerblijf := true } = false := by decide

/-- Art. 2.38 lid 1 en 5: de laatste dag voor de aangifte: de vijfde dag na de aanvang van het verblijf, of na de dag waarop iemand niet meer onder een
categorie van art. 2.6 valt (lid 4). In dat laatste geval loopt "de termijn van vijf dagen" "met ingang van de dag na" die gebeurtenis; dat is
dezelfde laatste dag. -/
@[artikel "2.38" 1, artikel "2.38" 4, artikel "2.38" 5]
def art2_38_uiterlijk (aanvang : Dag) : Dag := aanvang + 5

/-- Art. 2.38 lid 1: tijdig is een aangifte uiterlijk op de vijfde dag. -/
@[artikel "2.38" 1]
def art2_38_tijdig (aanvang aangifte : Dag) : Bool := decide (aangifte ≤ art2_38_uiterlijk aanvang)

/-- **Een diplomaat die blijft, heeft na zijn laatste werkdag vijf dagen, geen zes.** De termijn van lid 5 telt vijf dagen en begint de dag erna: op dag 1 tot en
met 5. -/
theorem art2_38_lid5_vijfDagen (d : Dag) : ((List.range 5).map (d + 1 + ·)).getLast? = some (art2_38_uiterlijk d) ∧
    art2_38_tijdig 10 15 = true ∧ art2_38_tijdig 10 16 = false := by
  refine ⟨?_, by decide, by decide⟩
  simp [List.range_succ, art2_38_uiterlijk, Nat.add_assoc]

/-- Art. 2.38 lid 1: waar de aangifte moet worden gedaan: de gemeente van het woonadres, of bij
gebrek daaraan van een gekozen briefadres. In persoon en schriftelijk. -/
@[artikel "2.38" 1]
def art2_38_gemeente {G : Type} (woonadresGemeente : Option G) (briefadresGemeente : G) : G :=
  woonadresGemeente.getD briefadresGemeente

/-- Art. 2.38 lid 3: wat bij de aangifte moet worden overgelegd, naast inlichtingen over
burgerlijke staat, nationaliteit en eerder verblijf. -/
@[artikel "2.38" 3]
inductive Art2_38_Stuk where
  | geschriftenBurgerlijkeStaat
  /-- Op verzoek: een beëdigde vertaling. -/
  | beedigdeVertaling
  /-- Bij komst uit Aruba, Curaçao, Sint Maarten of een openbaar lichaam. -/
  | verhuisbericht
  deriving DecidableEq, Repr

@[artikel "2.38" 3]
def art2_38_lid3_stukken (vertalingGevraagd uitCaribischGebied : Bool) : List Art2_38_Stuk :=
  [.geschriftenBurgerlijkeStaat] ++ (if vertalingGevraagd then [.beedigdeVertaling] else []) ++
    (if uitCaribischGebied then [.verhuisbericht] else [])

/-- **Het verhuisbericht hoort precies bij wie van de Caribische delen komt**, en zonder dat bericht volgt geen inschrijving (art. 2.5). -/
theorem art2_38_lid3_verhuisbericht (v c : Bool) : (art2_38_lid3_stukken v c).contains .verhuisbericht = !art2_5_inschrijvingMogelijk c false false ∧
    (art2_38_lid3_stukken v c).contains .beedigdeVertaling = v ∧ (art2_38_lid3_stukken v c).contains .geschriftenBurgerlijkeStaat = true := by
  cases v <;> cases c <;> decide

/-- Art. 2.39 lid 2: het venster voor aangifte van adreswijziging: niet eerder dan vier weken
vóór de beoogde datum, niet later dan de vijfde dag erna. -/
@[artikel "2.39" 2]
def art2_39_tijdig (adreswijziging aangifte : Dag) : Bool :=
  decide (adreswijziging ≤ aangifte + weken 4) && decide (aangifte ≤ adreswijziging + 5)

/-- Het venster van art. 2.39 telt 34 dagen (28 vooraf, de dag zelf en 5 erna). -/
theorem art2_39_venster :
    ((List.range 100).filter (fun d => art2_39_tijdig 50 d)).length = 34 := by decide

/-- Een aangifte vijf weken vooraf is te vroeg. -/
theorem art2_39_teVroeg : art2_39_tijdig 100 65 = false := by decide

/-- Art. 2.39 lid 1: aangifte bij het college van de gemeente van het nieuwe adres. -/
@[artikel "2.39" 1]
def art2_39_gemeente {G : Type} (_oud nieuw : G) : G := nieuw

/-- **Wie verhuist, meldt zich bij de nieuwe gemeente, niet bij de oude.** Wie voor het eerst komt, gaat naar de gemeente van zijn huis, en zonder huis naar die van
zijn briefadres. -/
theorem art2_38_art2_39_gemeente {G : Type} (oud nieuw brief : G) : art2_39_gemeente oud nieuw = nieuw ∧
    art2_38_gemeente (some nieuw) brief = nieuw ∧ art2_38_gemeente none brief = brief := ⟨rfl, rfl, rfl⟩

/-- Art. 2.40 lid 3 en 4: instellingen waar men een briefadres mag kiezen. -/
@[artikel "2.40"]
inductive Art2_40_Instelling where
  /-- Lid 3, aangewezen door Onze Minister. -/
  | gezondheidszorg
  | kinderbescherming
  | penitentiair
  /-- Lid 4, aangewezen door het college: beschermd wonen of opvang (Wmo 2015). -/
  | beschermdWonenOfOpvang
  deriving DecidableEq, Repr

/-- Art. 2.40 lid 3 en 4: wie een instelling aanwijst. -/
@[artikel "2.40" 3]
def Art2_40_Instelling.aanwijzer : Art2_40_Instelling → Orgaan
  | .beschermdWonenOfOpvang => college
  | _ => .onzeMinister

/-- Art. 2.40 lid 2: aanwijzing alleen als opname van het adres de persoonlijke levenssfeer
onevenredig zou kunnen schaden (open norm). -/
@[artikel "2.40" 2]
def art2_40_lid2_aanwijsbaar (onevenredigeSchade : Bool) : Bool := onevenredigeSchade

/-- Art. 2.40 lid 1 en 2.41 lid 1: mag betrokkene een briefadres kiezen terwijl hij een woonadres
heeft? Bij woonadres in een aangewezen instelling, of als de burgemeester het opnemen van het
woonadres om veiligheidsredenen onwenselijk vindt. -/
@[artikel "2.40", artikel "2.41"]
def art2_40_41_briefadresKeuze (aangewezenInstelling burgemeesterVeiligheid : Bool) : Bool :=
  aangewezenInstelling || burgemeesterVeiligheid

/-- Art. 2.41 lid 1: het oordeel ligt bij de burgemeester, niet bij het college. -/
@[artikel "2.41" 1]
def art2_41_oordeel : Orgaan := .gemeente .burgemeester

/-- **Of iemand een briefadres mag kiezen, bepaalt welk adres anderen zien.** Mag het, dan is het briefadres zijn adres in de zin van de wet; mag het niet, dan blijft
dat zijn huis. -/
theorem art2_40_41_zichtbaarAdres {A : Type} (huis brief : A) (instelling veiligheid : Bool) :
    art1_1_q_adres (some huis) (some brief) (art2_40_41_briefadresKeuze instelling veiligheid) = if instelling || veiligheid then some brief else some huis := by
  cases instelling <;> cases veiligheid <;> rfl

/-- **Het college wijst een opvanghuis aan, de minister een gevangenis; over gevaar gaat de burgemeester.** -/
theorem art2_40_41_drieOrganen : Art2_40_Instelling.beschermdWonenOfOpvang.aanwijzer = college ∧
    Art2_40_Instelling.penitentiair.aanwijzer = .onzeMinister ∧ Art2_40_Instelling.gezondheidszorg.aanwijzer = .onzeMinister ∧
    Art2_40_Instelling.kinderbescherming.aanwijzer = .onzeMinister ∧ art2_41_oordeel ≠ college := by decide

/-- Art. 2.42: wie briefadresgever kan zijn. -/
@[artikel "2.42"]
inductive Art2_42_Briefadresgever where
  /-- a: een natuurlijk persoon die als ingezetene is ingeschreven. -/
  | ingezetene
  /-- b: een rechtspersoon met zetel in Nederland, aangewezen door het college. -/
  | aangewezenRechtspersoon
  deriving DecidableEq, Repr

@[artikel "2.42"]
def art2_42_geschikt (natuurlijkPersoon ingezetene zetelInNederland aangewezenDoorCollege : Bool) :
    Option Art2_42_Briefadresgever :=
  if natuurlijkPersoon then (if ingezetene then some .ingezetene else none)
  else if zetelInNederland && aangewezenDoorCollege then some .aangewezenRechtspersoon
  else none

/-- Een niet-ingezetene (bijvoorbeeld iemand in het buitenland) kan geen briefadresgever zijn. -/
theorem art2_42_geenNietIngezetene (z a : Bool) : art2_42_geschikt true false z a = none := rfl

/-- **Een stichting kan pas een briefadres geven als de gemeente haar aanwijst**, en een buitenlandse stichting nooit. Een inwoner mag het zonder aanwijzing. -/
theorem art2_42_stichting (z a : Bool) : (art2_42_geschikt false false z a).isSome = (z && a) ∧
    art2_42_geschikt true true z a = some .ingezetene := by cases z <;> cases a <;> decide

/-- Art. 2.43 lid 1: de aangifteplicht bij vertrek. -/
@[artikel "2.43" 1]
def art2_43_aangifteplicht (p : Perioden) (verwachteDagenBuitenland : Nat) : Bool :=
  art2_21_vertrekdrempel p verwachteDagenBuitenland

/-- Art. 2.43 lid 1: het venster voor aangifte van vertrek. De termijn vangt aan op de vijfde dag
vóór de dag van vertrek en de aangifte geschiedt "voor zijn vertrek". -/
@[artikel "2.43" 1]
def art2_43_tijdig (vertrek aangifte : Dag) : Bool :=
  decide (vertrek ≤ aangifte + 5) && decide (aangifte < vertrek)

/-- Bevinding: "voor zijn vertrek" laat open of aangifte op de dag van vertrek zelf (vóór het
moment van vertrek) nog kan. Het model telt in dagen en vereist een dag vóór de vertrekdag. Het
venster is dan vijf dagen. -/
theorem art2_43_venster :
    ((List.range 100).filter (fun d => art2_43_tijdig 50 d)).length = 5 := by decide

/-- **Wie acht maanden op reis gaat, meldt zijn vertrek niet; wie negen maanden gaat wel.** Aangifte kan op zijn vroegst vijf dagen vooraf. -/
theorem art2_43_wereldreis : art2_43_aangifteplicht {} 243 = false ∧ art2_43_aangifteplicht {} 274 = true ∧ art2_43_aangifteplicht {} 244 = true ∧
    art2_43_tijdig 50 45 = true ∧ art2_43_tijdig 50 44 = false ∧ art2_43_tijdig 50 50 = false := by decide

/-- Een gezinslid zoals art. 2.43 lid 3 het bedoelt: met hetzelfde woonadres, en echtgenoot,
geregistreerd partner, levensgezel of bloed- of aanverwant tot en met de tweede graad. -/
@[artikel "2.43"]
structure Art2_43_Huisgenoot where
  /-- De vertrekplicht wordt door of voor dit gezinslid vervuld. -/
  aangifteVervuld : Bool
  deriving DecidableEq, Repr

/-- Art. 2.43 lid 3: de aangever verschijnt in persoon, tenzij alle gezinsleden met hetzelfde
woonadres hun vertrekplicht vervullen (of die voor hen wordt vervuld). Lid 3 onder a en b samen
komen daarop neer. -/
@[artikel "2.43" 3]
def art2_43_lid3_inPersoon (gezin : List Art2_43_Huisgenoot) : Bool :=
  !gezin.all (·.aangifteVervuld)

/-- Wie met het hele gezin vertrekt, hoeft niet in persoon te verschijnen; wie een gezinslid
achterlaat wel. Zo voorkomt de wet dat iemand een ander "wegmeldt". -/
theorem art2_43_lid3_achterblijver :
    art2_43_lid3_inPersoon [⟨true⟩, ⟨true⟩] = false ∧
    art2_43_lid3_inPersoon [⟨true⟩, ⟨false⟩] = true := by decide

/-- Art. 2.43 lid 4: een minderjarige verschijnt in persoon, tenzij het hele gezin vertrekt. -/
@[artikel "2.43" 4]
def art2_43_lid4_minderjarigeInPersoon (gezin : List Art2_43_Huisgenoot) : Bool :=
  art2_43_lid3_inPersoon gezin

/-- **Een kind dat met één ouder vertrekt terwijl de andere blijft, moet zich laten zien.** Zo ziet de gemeente het kind voordat het naar het buitenland gaat. -/
theorem art2_43_lid4_eenOuderBlijft (gezin : List Art2_43_Huisgenoot) :
    (art2_43_lid4_minderjarigeInPersoon gezin = true ↔ ∃ h ∈ gezin, h.aangifteVervuld = false) := by
  simp [art2_43_lid4_minderjarigeInPersoon, art2_43_lid3_inPersoon]

/-- Een informatieplicht van de burger in § 5. -/
structure Informatieplicht where
  artikel : String
  /-- Op eigen initiatief (zo spoedig mogelijk) of alleen op verzoek van het college. -/
  opEigenInitiatief : Bool
  /-- Desgevraagd in persoon. -/
  inPersoon : Bool
  deriving DecidableEq, Repr

/-- Art. 2.44–2.47, 2.50–2.51: de informatieplichten. -/
@[artikel "2.44", artikel "2.51"]
def art2_44_51_informatieplichten : List Informatieplicht := [
  ⟨"2.44: feiten burgerlijke staat en nationaliteit buiten Nederland", true, true⟩,
  ⟨"2.45 lid 1: inlichtingen over de eigen aangifte", false, true⟩,
  ⟨"2.45 lid 4: briefadresgever over het briefadres", false, true⟩,
  ⟨"2.46: burgerlijke staat en nationaliteit op verzoek", false, true⟩,
  ⟨"2.47: bij redelijk vermoeden van verzuim, binnen gestelde termijn", false, true⟩,
  ⟨"2.50: hoofd van een aangewezen instelling of bedrijf", false, false⟩,
  ⟨"2.51: nabestaanden van een in het buitenland overleden ingezetene", false, false⟩ ]

/-- Art. 2.44 is de enige informatieplicht die de burger uit zichzelf moet nakomen. -/
theorem art2_44_enigeEigenInitiatief :
    (art2_44_51_informatieplichten.filter (·.opEigenInitiatief)).length = 1 := by decide

/-- Art. 2.45 lid 2: in de aangifte van een briefadres staan de redenen, met een schriftelijke
instemmingsverklaring van de briefadresgever. -/
@[artikel "2.45" 2]
def art2_45_lid2_volledig (redenenVermeld instemmingBriefadresgever : Bool) : Bool :=
  redenenVermeld && instemmingBriefadresgever

/-- **Zonder reden of zonder instemming geen briefadres.** -/
theorem art2_45_beideNodig : art2_45_lid2_volledig true false = false ∧ art2_45_lid2_volledig false true = false ∧
    art2_45_lid2_volledig true true = true := by decide

/-- Over wie een verplichting gaat (art. 2.48). -/
@[artikel "2.48"]
structure Art2_48_Betrokkene where
  leeftijd : Nat
  /-- Inwonend bij ouders, voogden of verzorgers. -/
  inwonend : Bool := true
  onderCuratele : Bool := false
  /-- De minderjarige van 16 of 17 vervult de verplichting zelf. -/
  vervultZelf : Bool := false
  deriving DecidableEq, Repr

/-- Wie de verplichtingen van art. 2.38, 2.39 en 2.43–2.47 draagt. -/
@[artikel "2.48"]
inductive Art2_48_Plichtige where
  | zelf
  | oudersVoogdenVerzorgers
  | curator
  deriving DecidableEq, Repr

/-- Art. 2.48: de plichtige. -/
@[artikel "2.48"]
def art2_48_plichtige (b : Art2_48_Betrokkene) : Art2_48_Plichtige :=
  if b.onderCuratele then .curator                                         -- c
  else if b.leeftijd < 16 then .oudersVoogdenVerzorgers                    -- a
  else if b.leeftijd < 18 && b.inwonend && !b.vervultZelf then .oudersVoogdenVerzorgers -- b
  else .zelf

/-- Een 17-jarige die niet bij zijn ouders woont, draagt de plichten zelf; een inwonende
17-jarige alleen als hij ze zelf vervult. -/
theorem art2_48_zeventienjarige :
    art2_48_plichtige { leeftijd := 17, inwonend := false } = .zelf ∧
    art2_48_plichtige { leeftijd := 17 } = .oudersVoogdenVerzorgers ∧
    art2_48_plichtige { leeftijd := 17, vervultZelf := true } = .zelf := by decide

/-- **Voor een kind onder de 16 staan de ouders in, ook als het elders woont of het zelf wil doen; vanaf 18 niemand meer.** Bij curatele gaat de curator voor. -/
theorem art2_48_leeftijdsgrenzen (i z : Bool) : art2_48_plichtige { leeftijd := 15, inwonend := i, vervultZelf := z } = .oudersVoogdenVerzorgers ∧
    art2_48_plichtige { leeftijd := 18, inwonend := i, vervultZelf := z } = .zelf ∧
    art2_48_plichtige { leeftijd := 16, inwonend := i, vervultZelf := z } = (if i && !z then .oudersVoogdenVerzorgers else .zelf) ∧
    art2_48_plichtige { leeftijd := 40, onderCuratele := true, inwonend := i, vervultZelf := z } = .curator := by cases i <;> cases z <;> decide

/-- Art. 2.49 lid 1: wie de verplichting van een ander mag vervullen. -/
@[artikel "2.49" 1]
inductive Art2_49_Vertegenwoordiger where
  /-- a: ouder en meerderjarig kind met hetzelfde woonadres, voor elkaar. -/
  | ouderOfKind
  /-- b: echtgenoten of geregistreerde partners met hetzelfde woonadres. -/
  | partner
  /-- c: een meerderjarige met schriftelijke machtiging. -/
  | gemachtigde
  /-- d: het hoofd van een zorginstelling (of naasten) voor een wilsonbekwame bewoner, met een
  verklaring van het hoofd. -/
  | zorginstelling
  deriving DecidableEq, Repr

/-- Over welke verplichting het gaat. -/
@[artikel "2.49"]
inductive Art2_49_Plicht where
  /-- Art. 2.38: aangifte van verblijf en adres. -/
  | eersteAangifte
  /-- Art. 2.39: adreswijziging. -/
  | adreswijziging
  /-- Art. 2.43: vertrek. -/
  | vertrek
  /-- Art. 2.44–2.46: inlichtingen. -/
  | inlichtingen
  deriving DecidableEq, Repr

/-- Art. 2.49: kan deze vertegenwoordiger deze verplichting vervullen?
* lid 1: 2.39 en 2.44–2.46, alle vier vormen;
* lid 3: 2.38 alleen in bij AMvB bepaalde gevallen;
* lid 4: 2.43 alleen onder a, b en d (geen gemachtigde), en voor a en b alleen als de
  vertegenwoordiger zelf ook vertrekt en het hele gezin de plicht vervult. -/
@[artikel "2.49"]
def art2_49_vervulbaar (v : Art2_49_Vertegenwoordiger) (p : Art2_49_Plicht)
    (amvbGeval zelfOokVertrek heleGezinVervult : Bool) : Bool :=
  match p with
  | .adreswijziging | .inlichtingen => true
  | .eersteAangifte => amvbGeval
  | .vertrek =>
    match v with
    | .gemachtigde => false
    | .zorginstelling => true
    | .ouderOfKind | .partner => amvbGeval || (zelfOokVertrek && heleGezinVervult)

/-- Een gemachtigde kan geen vertrek melden voor een ander; voor een adreswijziging wel. -/
theorem art2_49_gemachtigdeVertrek (a b c : Bool) :
    art2_49_vervulbaar .gemachtigde .vertrek a b c = false ∧
    art2_49_vervulbaar .gemachtigde .adreswijziging a b c = true := ⟨rfl, rfl⟩

/-- **Een man kan zijn vrouw niet alleen uitschrijven.** Vertrek melden voor een partner kan pas als hij zelf ook gaat en het hele gezin meegaat. Voor een eerste
inschrijving kan niemand voor een ander optreden, tenzij een algemene maatregel van bestuur het geval noemt. -/
theorem art2_49_partnerUitschrijven (z h a : Bool) (v : Art2_49_Vertegenwoordiger) :
    art2_49_vervulbaar .partner .vertrek false z h = (z && h) ∧ art2_49_vervulbaar .partner .vertrek true z h = true ∧
    art2_49_vervulbaar .zorginstelling .vertrek a z h = true ∧ art2_49_vervulbaar v .eersteAangifte a z h = a := by
  cases z <;> cases h <;> cases a <;> cases v <;> decide

/-- Art. 2.50: het hoofd van een aangewezen instelling of bedrijf geeft inlichtingen over wie er
voor onbepaalde tijd verblijft of in drie maanden ten minste twee derde van de tijd overnacht. -/
@[artikel "2.50"]
def art2_50_meldplichtigVerblijf (p : Perioden) (onbepaaldeTijd : Bool) (nachtenDrieMaanden : Nat) :
    Bool :=
  onbepaaldeTijd || tenMinsteTweeDerde nachtenDrieMaanden p.drieMaanden

/-- **Een hotel meldt een gast die drie maanden blijft, niet een gast van zes weken.** De grens ligt op 61 van de 91 nachten. -/
theorem art2_50_hotelgast : art2_50_meldplichtigVerblijf {} false 61 = true ∧ art2_50_meldplichtigVerblijf {} false 60 = false ∧
    art2_50_meldplichtigVerblijf {} true 0 = true := by decide

/-- Art. 2.52: wie in persoon verschijnt, legt desgevraagd een identiteitsdocument over (art. 1
Wet op de identificatieplicht); ouders en curatoren laten de vertegenwoordigde zo nodig
verschijnen (lid 2). -/
@[artikel "2.52"]
def art2_52_identificatie (inPersoon gevraagd : Bool)
    (overgelegd : Option WetOpDeIdentificatieplicht.Document) : Bool :=
  !(inPersoon && gevraagd) || overgelegd.any WetOpDeIdentificatieplicht.art1_identiteitsbewijs

/-- **Wie voor de balie staat en geen document laat zien, voldoet niet**, maar alleen als de ambtenaar erom vraagt en hij er in persoon is. -/
theorem art2_52_zonderDocument (p g : Bool) : art2_52_identificatie p g none = !(p && g) := by cases p <;> cases g <;> rfl

/-! ## § 6. Art. 2.53–2.61: de rechten van de burger -/

/-- Een verzoek op grond van § 6. -/
@[artikel "2.53"]
inductive Art2_53_Verzoek where
  /-- Art. 2.55: inzage (art. 15 AVG). -/
  | inzage
  /-- Art. 2.56: geslachtsnaamgebruik. -/
  | naamgebruik
  /-- Art. 2.56a: gegevens over een levenloos geboren kind opnemen of verwijderen. -/
  | overledenKind
  /-- Art. 2.57: verwijdering na adoptie of geslachtswijziging. -/
  | verwijdering
  /-- Art. 2.58: rectificatie of wissing (art. 16 en 17 AVG). -/
  | rectificatie
  /-- Art. 2.59: geheimhouding (beperking van verstrekking aan derden). -/
  | geheimhouding
  deriving DecidableEq, Repr

/-- Waar een verzoek kan worden ingediend. -/
inductive Loket where
  | bijhoudingsgemeente
  | andereGemeente
  /-- Onze Minister, door tussenkomst van een inschrijfvoorziening. -/
  | minister
  deriving DecidableEq, Repr

/-- Art. 2.53: elk verzoek bij de bijhoudingsgemeente; inzage ook bij elke andere gemeente en bij
Onze Minister. -/
@[artikel "2.53"]
def art2_53_loketToegestaan : Art2_53_Verzoek → Loket → Bool
  | _, .bijhoudingsgemeente => true
  | .inzage, _ => true
  | _, _ => false

/-- **Inzage kan overal, elk ander verzoek alleen bij de eigen gemeente.** -/
theorem art2_53_alleenInzageOveral (v : Art2_53_Verzoek) : (art2_53_loketToegestaan v .andereGemeente = true ↔ v = .inzage) ∧
    (art2_53_loketToegestaan v .minister = true ↔ v = .inzage) ∧ art2_53_loketToegestaan v .bijhoudingsgemeente = true := by cases v <;> decide

/-- Art. 2.54 lid 1: binnen vier weken na inschrijving (of na het ingezetene worden) stuurt het
college een volledig overzicht van de persoonslijst. -/
@[artikel "2.54" 1]
def art2_54_uiterlijk (inschrijving : Dag) : Dag := inschrijving + weken 4

/-- Art. 2.55–2.59: de beslistermijn in dagen. Art. 2.58 kan worden verlengd. -/
@[artikel "2.55", artikel "2.56", artikel "2.56a", artikel "2.57", artikel "2.58", artikel "2.58a", artikel "2.59"]
def art2_55_59_termijn : Art2_53_Verzoek → Nat
  | _ => weken 4

/-- Art. 2.55 lid 1 en 4 met art. 15 AVG: het college heeft op tijd en volledig aan het verzoek om inzage
voldaan, na een deugdelijke vaststelling van de identiteit van de verzoeker. -/
@[artikel "2.55"]
def art2_55_inzageVoldaan (verzoek antwoordOp : Dag) (v : AVG.Art15_Verwerking)
    (a : AVG.Art15_Antwoord) (identiteitVastgesteld : Bool) : Bool :=
  identiteitVastgesteld && decide (antwoordOp ≤ verzoek + art2_55_59_termijn .inzage) &&
    AVG.art15_voldaan v a

/-- Art. 2.58 lid 3: de termijn voor rectificatie, na `n` verlengingen van acht weken. Verlenging
mag alleen als het verzoek de burgerlijke staat of de nationaliteit betreft. -/
@[artikel "2.58" 3]
def art2_58_termijn (burgerlijkeStaatOfNationaliteit : Bool) (verlengingen : Nat) : Nat :=
  weken 4 + (if burgerlijkeStaatOfNationaliteit then verlengingen * weken 8 else 0)

/-- Bevinding: art. 2.58 lid 3 staat verlenging "met telkens acht weken" toe zonder maximum. Een
verzoek over de burgerlijke staat kan zo onbeperkt worden aangehouden; art. 12 lid 3 AVG staat
ten hoogste twee maanden verlenging toe. -/
theorem art2_58_onbegrensd (n : Nat) : art2_58_termijn true n ≥ n * 56 := by
  simp [art2_58_termijn, weken]

/-- Een rectificatie van een adres kan niet worden verlengd. -/
theorem art2_58_adresNietVerlengbaar (n : Nat) : art2_58_termijn false n = 28 := by
  simp [art2_58_termijn, weken]

/-- Art. 2.55 lid 2 (van overeenkomstige toepassing via 2.57 lid 5, 2.58 lid 4, 2.59 lid 2): wie
het verzoek doet. -/
@[artikel "2.55" 2]
def art2_55_lid2_verzoeker (b : Art2_48_Betrokkene) : Art2_48_Plichtige :=
  if b.onderCuratele then .curator
  else if b.leeftijd < 16 then .oudersVoogdenVerzorgers
  else .zelf

/-- **Een thuiswonende 16-jarige mag zijn gegevens zelf opvragen, maar zijn ouders blijven verantwoordelijk voor de aangifte.** De rechten van art. 2.55 gaan eerder
over dan de plichten van art. 2.48. Onder de 16 en bij curatele vallen zij samen. -/
theorem art2_55_art2_48 : art2_55_lid2_verzoeker { leeftijd := 16 } = .zelf ∧ art2_48_plichtige { leeftijd := 16 } = .oudersVoogdenVerzorgers ∧
    art2_55_lid2_verzoeker { leeftijd := 15 } = .oudersVoogdenVerzorgers ∧ art2_48_plichtige { leeftijd := 15 } = .oudersVoogdenVerzorgers ∧
    art2_55_lid2_verzoeker { leeftijd := 30, onderCuratele := true } = art2_48_plichtige { leeftijd := 30, onderCuratele := true } := by decide

/-- Art. 2.57: wat op verzoek wordt verwijderd. -/
@[artikel "2.57"]
inductive Art2_57_Grond where
  /-- Lid 1: adoptiefkind van 16 of ouder: naam, ouders, verloren nationaliteit, adres en
  verblijf van vóór de adoptie. -/
  | adoptiefkind
  /-- Lid 2: de ouder wiens familierechtelijke betrekkingen door adoptie zijn verbroken: alle
  gegevens over het kind. -/
  | verbrokenOuder
  /-- Lid 3: na wijziging van de geslachtsvermelding: naam, geslacht, naamgebruik van vóór de
  wijziging. -/
  | geslachtswijziging
  /-- Lid 4: ingeschrevene van 16 of ouder: oude naam en geslacht van een ouder, (eerdere)
  partner of kind na diens geslachtswijziging. -/
  | geslachtswijzigingVerwant
  deriving DecidableEq, Repr

/-- Art. 2.57: minimumleeftijd van de verzoeker, als die er is. -/
@[artikel "2.57"]
def Art2_57_Grond.minimumleeftijd : Art2_57_Grond → Option Nat
  | .adoptiefkind | .geslachtswijzigingVerwant => some 16
  | _ => none

/-- Art. 2.57: mag de verzoeker het verzoek zelf doen? Bij lid 3 geldt via lid 5 art. 2.55 lid 2
(ouders voor kinderen onder 16). -/
@[artikel "2.57"]
def art2_57_zelfVerzoeken (g : Art2_57_Grond) (leeftijd : Nat) : Bool :=
  match g.minimumleeftijd with
  | some m => decide (m ≤ leeftijd)
  | none => match g with
    | .geslachtswijziging => decide (16 ≤ leeftijd)
    | _ => true

/-- Art. 2.57 lid 1–5: wie het verzoek doet, of `none` als het nog niet kan. Bij lid 3 en 4 geldt art. 2.55 lid 2 (lid 5). -/
@[artikel "2.57" 5]
def art2_57_verzoeker (g : Art2_57_Grond) (b : Art2_48_Betrokkene) : Option Art2_48_Plichtige :=
  if g.minimumleeftijd.any (b.leeftijd < ·) then none
  else match g with
    | .geslachtswijziging | .geslachtswijzigingVerwant => some (art2_55_lid2_verzoeker b)
    | .adoptiefkind | .verbrokenOuder => some .zelf

/-- **Bevinding: ouders kunnen de oude naam van een andere ouder niet laten weghalen bij hun jonge kind.** Lid 5 laat de regel dat ouders optreden voor een kind onder de
16 ook gelden bij lid 4, maar lid 4 geeft het recht alleen aan wie 16 is. Die verwijzing heeft voor ouders dus geen gevolg. Bij lid 3, de eigen
geslachtswijziging van het kind, werkt zij wel. -/
theorem art2_57_lid5_oudersLeeg (b : Art2_48_Betrokkene) : art2_57_verzoeker .geslachtswijzigingVerwant b ≠ some .oudersVoogdenVerzorgers ∧
    art2_57_verzoeker .geslachtswijziging { leeftijd := 15 } = some .oudersVoogdenVerzorgers ∧
    art2_57_verzoeker .geslachtswijzigingVerwant { leeftijd := 15 } = none ∧ art2_57_verzoeker .geslachtswijzigingVerwant { leeftijd := 16 } = some .zelf := by
  refine ⟨?_, by decide, by decide, by decide⟩
  simp only [art2_57_verzoeker, Art2_57_Grond.minimumleeftijd, art2_55_lid2_verzoeker, Option.any_some, decide_eq_true_eq]
  split
  · simp
  · split <;> simp_all

/-- Wie zelf mag verzoeken, is de verzoeker, en andersom, zolang er geen curator is. -/
theorem art2_57_zelf (g : Art2_57_Grond) (n : Nat) : art2_57_zelfVerzoeken g n = (art2_57_verzoeker g { leeftijd := n } == some .zelf) := by
  by_cases h : n < 16
  · have h' : ¬ 16 ≤ n := by omega
    cases g <;> simp [art2_57_zelfVerzoeken, art2_57_verzoeker, Art2_57_Grond.minimumleeftijd, art2_55_lid2_verzoeker, h, h'] <;> rfl
  · have h' : 16 ≤ n := by omega
    cases g <;> simp [art2_57_zelfVerzoeken, art2_57_verzoeker, Art2_57_Grond.minimumleeftijd, art2_55_lid2_verzoeker, h, h']

/-- Art. 2.60: beslissingen van het college die gelijkstaan met een besluit in de zin van de Awb
(bezwaar en beroep staan open). -/
@[artikel "2.60"]
inductive Art2_60_Beslissing where
  /-- a: een aangifte (deels) niet volgen. -/
  | aangifteNietGevolgd
  /-- b: een gegeven over de burgerlijke staat niet opnemen, of een geschrift niet als akte
  aanmerken. -/
  | burgerlijkeStaatNietOpgenomen
  /-- c. -/
  | nationaliteitNietOpgenomen
  /-- d: ambtshalve inschrijving of opneming waar aangifte had moeten plaatsvinden. -/
  | ambtshalveInschrijving
  /-- e. -/
  | ambtshalveWijziging
  /-- f: aantekening van onjuistheid of strijd met de openbare orde. -/
  | aantekening
  /-- g: een verzoek op grond van art. 2.55–2.59 niet inwilligen. -/
  | verzoekGeweigerd
  deriving DecidableEq, Repr

/-- Art. 2.60: elke beslissing in de lijst geldt als besluit in de zin van de Awb. Een andere beslissing
(`none`) is alleen een besluit als zij zelf aan art. 1:3 Awb voldoet. -/
@[artikel "2.60"]
def art2_60_besluitAwb (b : Option Art2_60_Beslissing) (f : Awb.Besluitfeiten) : Prop :=
  b.isSome = true ∨ Awb.art1_3_besluit f

/-- Een beslissing uit de lijst is een besluit, ook als zij niet op rechtsgevolg is gericht. -/
theorem art2_60_gelijkgesteld (b : Art2_60_Beslissing) (f : Awb.Besluitfeiten) :
    art2_60_besluitAwb (some b) f := .inl rfl

/-- Art. 2.60 onder f: de aantekeningen die als besluit gelden. -/
@[artikel "2.60"]
def art2_60_f_aantekeningen : List Aantekening := [.onjuist, .strijdOpenbareOrde]

/-- Bevinding: art. 2.60 onder f noemt alleen een aantekening over onjuistheid of strijd met de
openbare orde. Een aantekening "in onderzoek" (art. 2.26) staat er niet in; daartegen staat alleen
bezwaar open als die aantekening zelf een besluit is volgens art. 1:3 Awb. Toch heeft zij gevolgen:
afnemers zijn niet meer aan het gegeven gebonden (art. 1.7 lid 2 onder a). -/
theorem art2_60_f_geenOnderzoek : art2_60_f_aantekeningen.contains .onderzoek = false := by decide

/-- Art. 2.61 lid 2 en 3: bij een besluit over het Nederlanderschap of staatloosheid staat alleen
een verzoek bij de rechtbank Den Haag open (art. 17 RWN of art. 2 Wet vaststellingsprocedure
staatloosheid), niet het gewone Awb-beroep. -/
@[artikel "2.61"]
inductive Art2_61_Rechtsgang where
  | awb
  | rechtbankDenHaagArt17RWN
  | rechtbankDenHaagStaatloosheid
  deriving DecidableEq, Repr

@[artikel "2.61"]
def art2_61_rechtsgang (nederlanderschap staatloosheid : Bool) : Art2_61_Rechtsgang :=
  if nederlanderschap then .rechtbankDenHaagArt17RWN
  else if staatloosheid then .rechtbankDenHaagStaatloosheid
  else .awb

/-- **Wie vindt dat hij Nederlander is, moet naar Den Haag.** Voor staatloosheid geldt dat ook, met een ander verzoek; al het andere gaat langs de gewone weg. -/
theorem art2_61_denHaag (s : Bool) : art2_61_rechtsgang true s = .rechtbankDenHaagArt17RWN ∧ art2_61_rechtsgang false true = .rechtbankDenHaagStaatloosheid ∧
    art2_61_rechtsgang false false = .awb := by cases s <;> decide

/-! ## Overige artikelen van § 5 en § 6 -/

/-- Art. 2.46: inlichtingenplicht van de ingezetene op verzoek. -/
@[artikel "2.46"]
def art2_46_plicht : Informatieplicht :=
  ⟨"2.46: burgerlijke staat en nationaliteit op verzoek", false, true⟩

/-- Art. 2.47: bij een redelijk vermoeden van verzuim noemt het college een termijn; de
inlichtingen zijn tijdig als zij binnen die termijn komen. -/
@[artikel "2.47"]
def art2_47_tijdig (verzoek termijnDagen ontvangst : Dag) : Bool :=
  decide (ontvangst ≤ verzoek + termijnDagen)

/-- **Antwoord op de laatste dag is nog op tijd.** -/
theorem art2_47_laatsteDag (v t : Dag) : art2_47_tijdig v t (v + t) = true ∧ art2_47_tijdig v t (v + t + 1) = false := by simp [art2_47_tijdig]

/-- Art. 2.51: de nabestaanden die op verzoek inlichtingen geven over een overlijden in het
buitenland. -/
@[artikel "2.51"]
inductive Art2_51_Nabestaande where
  | echtgenoot
  | geregistreerdPartner
  /-- Andere nabestaanden tot en met de tweede graad. -/
  | verwant (graad : Nat)
  deriving DecidableEq, Repr

@[artikel "2.51"]
def art2_51_plichtig : Art2_51_Nabestaande → Bool
  | .verwant g => decide (g ≤ 2)
  | _ => true

/-- **Een broer of kleinkind moet helpen, een neef niet.** Een echtgenoot altijd. -/
theorem art2_51_neef : art2_51_plichtig (.verwant 2) = true ∧ art2_51_plichtig (.verwant 3) = false ∧ art2_51_plichtig .echtgenoot = true ∧
    art2_51_plichtig .geregistreerdPartner = true := by decide

/-- Art. 2.56 lid 1: opneming van naamgebruik, kosteloos binnen vier weken; lid 2: terstond
schriftelijke mededeling. -/
@[artikel "2.56" 1]
def art2_56_uiterlijk (verzoek : Dag) : Dag := verzoek + weken 4

/-- Art. 2.56a lid 1: het college neemt op verzoek van de ouder gegevens op over een levenloos
geboren kind, als de ouder als ingezetene is of wordt ingeschreven. Lid 4: verwijdering op
verzoek. -/
@[artikel "2.56a" 1]
def art2_56a_lid1_opnemen (schriftelijkVerzoek ouderIngezetene : Bool) : Bool :=
  schriftelijkVerzoek && ouderIngezetene

/-- **Een ouder die in het buitenland woont, kan een levenloos geboren kind niet laten opnemen.** Vragen moet schriftelijk. -/
theorem art2_56a_ouderInBuitenland : art2_56a_lid1_opnemen true true = true ∧ art2_56a_lid1_opnemen true false = false ∧
    art2_56a_lid1_opnemen false true = false := by decide

/-- Art. 2.56a lid 1 gaat voor art. 2.11 lid 1 (art. 2.11 lid 2). -/
theorem art2_56a_art2_11 : art2_11_kindOpnemen true false true = true := rfl

/-- Art. 2.58a en 3.20a: het recht op beperking van de verwerking (art. 18 AVG) geldt niet voor
de bijhouding en de verstrekking. -/
@[artikel "2.58a"]
def art2_58a_avgArt18VanToepassing : Bool := false

/-- Art. 2.59 lid 1: geheimhouding op verzoek, kosteloos, binnen vier weken, of direct als het
verzoek bij de aangifte van verblijf en adres wordt gedaan. -/
@[artikel "2.59" 1]
def art2_59_uiterlijk (verzoek : Dag) (bijAangifte : Bool) : Dag :=
  if bijAangifte then verzoek else verzoek + weken 4

/-- **Geheimhouding werkt meteen als je er bij de aangifte om vraagt; anders kan het vier weken duren**, net als inzage, naamgebruik en het eerste overzicht. -/
theorem art2_59_meteen (v : Dag) : art2_59_uiterlijk v true = v ∧ art2_59_uiterlijk v false = v + art2_55_59_termijn .geheimhouding ∧
    art2_56_uiterlijk v = v + art2_55_59_termijn .naamgebruik ∧ art2_54_uiterlijk v = v + 28 := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 2.54 lid 4: bij de aangifte van verblijf en adres wordt betrokkene schriftelijk gewezen
op het recht van art. 2.59. -/
@[artikel "2.59"]
def art2_59_gewezenBijAangifte : Bool := true

end Wetgeving.WetBasisregistratiePersonen
