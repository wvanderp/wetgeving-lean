import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkVereisten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.LatereVermeldingen

/-!
# Burgerlijk Wetboek Boek 1, titel 5, afdeling 2–4: melden, stuiten en voltrekken (art. 1:44–1:68)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

De beëdigde verklaring over de geboorte (art. 1:45) staat in `Boek1/BeedigdeVerklaring.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het voornemen kenbaar maken (art. 1:44–1:49a) -/

/-- Wat de aanstaande echtgenoten aan de ambtenaar geven (art. 1:44 lid 1 onder a–j). -/
@[artikel "1:44" 1]
inductive Huwelijksgegeven where
  /-- a: persoonsgegevens, en de verklaring dat zij geen verwanten in de derde of vierde graad zijn of de beëdigde verklaring van art. 1:41a. -/
  | persoonEnVerwantschap
  /-- b: toestemmingen; mogen ook nog bij de voltrekking worden gegeven. -/
  | toestemmingen
  /-- c: overlijdensgegevens van wie anders toestemming had moeten geven. -/
  | overledenToestemmers
  /-- d: ontbinding van eerdere huwelijken en partnerschappen. -/
  | eerdereRelaties
  /-- e: opheffing van een stuiting. -/
  | opgehevenStuiting
  /-- f: ontheffing of vergunning van de minister (art. 1:41 lid 2 en 1:66). -/
  | ontheffingMinister
  /-- g: vrijstelling van de wachttijd (art. 1:62). -/
  | vrijstellingWachttijd
  /-- h. -/
  | getuigen
  /-- i: verklaring tegen een schijnhuwelijk en over het verblijfsrecht. -/
  | geenSchijnhuwelijk
  /-- j. -/
  | gemeenteVanVoltrekking
  deriving DecidableEq, Repr

/-- Wat er in dit geval speelt. -/
structure Meldsituatie where
  toestemmingVereist : Bool := false
  toestemmerOverleden : Bool := false
  eerdereRelatie : Bool := false
  gestuit : Bool := false
  ontheffingNodig : Bool := false
  vrijstellingVerkregen : Bool := false
  /-- Allebei Nederlander of met een sterk verblijfsrecht (`sterkVerblijfsrecht`). -/
  beidenSterkVerblijfsrecht : Bool := true
  deriving DecidableEq, Repr

@[artikel "1:44" 1]
def Huwelijksgegeven.nodig (s : Meldsituatie) : Huwelijksgegeven → Bool
  | .persoonEnVerwantschap | .getuigen | .gemeenteVanVoltrekking => true
  | .toestemmingen => s.toestemmingVereist
  | .overledenToestemmers => s.toestemmerOverleden
  | .eerdereRelaties => s.eerdereRelatie
  | .opgehevenStuiting => s.gestuit
  | .ontheffingMinister => s.ontheffingNodig
  | .vrijstellingWachttijd => s.vrijstellingVerkregen
  | .geenSchijnhuwelijk => !s.beidenSterkVerblijfsrecht

/-- Art. 1:44 lid 1 en 2: in Nederland trouwen kan als een van beiden Nederlander is of hier zijn gewone verblijfplaats heeft. Wonen allebei in het buitenland,
dan moet er een Nederlander bij zijn en kan het melden alleen in Den Haag; anders bij elke gemeente. -/
@[artikel "1:44" 1, artikel "1:44" 2]
def art1_44_melden (eenIsNederlander eenVerblijftInNederland beidenWonenBuitenNederland : Bool) (gemeente : String) : Bool :=
  if beidenWonenBuitenNederland then eenIsNederlander && gemeente == "'s-Gravenhage" else eenIsNederlander || eenVerblijftInNederland

/-- Art. 1:45a: kunnen overlijdensgegevens niet worden nagegaan en is er geen akte, dan volstaat een beëdigde verklaring, die in de huwelijksakte komt. -/
@[artikel "1:45a"]
def art1_45a_verklaringMag (verifieerbaar akteOverTeLeggen : Bool) : Bool := !verifieerbaar && !akteOverTeLeggen

/-- Art. 1:62 lid 1: de eerste dag waarop getrouwd mag worden: de veertiende na de melding. Vrijstelling van het openbaar ministerie om gewichtige redenen (lid 2) neemt
de wachttijd weg. -/
@[artikel "1:62" 1, artikel "1:62" 2]
def art1_62_vanaf (gemeld : Dag) (vrijstelling : Bool) : Dag := if vrijstelling then gemeld else gemeld + 14

/-- Art. 1:46: de laatste dag. Na een jaar moet het voornemen opnieuw worden gemeld. -/
@[artikel "1:46"]
def art1_46_totEnMet (gemeld : Dag) : Dag := Kalender.jarenLater gemeld 1

/-- Mag op deze dag worden getrouwd, wat de termijnen betreft? -/
@[artikel "1:46", artikel "1:62"]
def binnenHuwelijksvenster (gemeld op : Dag) (vrijstelling : Bool := false) : Bool :=
  decide (art1_62_vanaf gemeld vrijstelling ≤ op) && decide (op ≤ art1_46_totEnMet gemeld)

/-- Wie op 9 februari 2024 meldt, kan trouwen van 23 februari 2024 tot en met 9 februari 2025. -/
example : binnenHuwelijksvenster (Datum.nr ⟨2024, 2, 9⟩) (Datum.nr ⟨2024, 2, 22⟩) = false ∧
    binnenHuwelijksvenster (Datum.nr ⟨2024, 2, 9⟩) (Datum.nr ⟨2024, 2, 23⟩) = true ∧
    binnenHuwelijksvenster (Datum.nr ⟨2024, 2, 9⟩) (Datum.nr ⟨2025, 2, 9⟩) = true ∧
    binnenHuwelijksvenster (Datum.nr ⟨2024, 2, 9⟩) (Datum.nr ⟨2025, 2, 10⟩) = false := by decide +kernel

/-- Art. 1:48: hertrouwt een ouder die gezag heeft over kinderen uit een vorig huwelijk, dan hoort de rechtbank van zijn woonplaats dat. Na een geregistreerd partnerschap
zegt de tekst dat niet, maar art. 1:80a lid 5 past de bepaling wel op het aangaan van een partnerschap toe. -/
@[artikel "1:48"]
def art1_48_kennisgeving (hertrouwt gezagOverKindVorigHuwelijk : Bool) : Bool := hertrouwt && gezagOverKindVorigHuwelijk

/-- Art. 1:49 lid 1 en 2: een trouwbelofte geeft geen recht op een huwelijk of op schadevergoeding, ook niet als dat is afgesproken. Alleen na de melding kan het
werkelijk geleden verlies worden gevorderd, zonder gederfde winst en binnen achttien maanden na de melding. `gevorderd`: de dag van de vordering. -/
@[artikel "1:49" 1, artikel "1:49" 2]
def art1_49_schade (gemeld : Option Dag) (gevorderd : Dag) (verlies _gederfdeWinst : Nat) : Nat :=
  match gemeld with
  | some d => if gevorderd < Kalender.maandenLater d 18 then verlies else 0
  | none => 0

/-- **De vordering loopt vanaf de melding, niet vanaf het afhaken**: haakt iemand af in de laatste maand waarin het huwelijk nog kan, dan blijft er een halfjaar over. -/
theorem art1_49_vanafMelding :
    art1_49_schade (some (Datum.nr ⟨2024, 2, 9⟩)) (Datum.nr ⟨2025, 8, 8⟩) 100 50 = 100 ∧
      art1_49_schade (some (Datum.nr ⟨2024, 2, 9⟩)) (Datum.nr ⟨2025, 8, 9⟩) 100 50 = 0 ∧ art1_49_schade none 0 100 50 = 0 := by decide +kernel

/-- Wie de verklaring van huwelijksbevoegdheid afgeeft (art. 1:49a lid 2). -/
@[artikel "1:49a" 2]
inductive AfgeverBevoegdheid where
  | ambtenaarWoonplaats
  | ambtenaarLaatsteWoonplaats
  | diplomatiekeVertegenwoordiging
  deriving DecidableEq, Repr

@[artikel "1:49a" 1, artikel "1:49a" 2]
def art1_49a_afgever (woontInNederland woondeInNederland : Bool) : AfgeverBevoegdheid :=
  if woontInNederland then .ambtenaarWoonplaats else if woondeInNederland then .ambtenaarLaatsteWoonplaats else .diplomatiekeVertegenwoordiging

/-- Art. 1:49a lid 1 en 3: een Nederlander die in het buitenland trouwt krijgt de verklaring als er naar Nederlands recht geen beletsel is. De geldigheid (lid 4) staat bij
`art1_49a_geldig`. **Lid 3 laat de gegevens van "artikel 27b" nagaan, maar dat artikel gaat over de griffier die een beschikking verstuurt.** -/
@[artikel "1:49a" 1, artikel "1:49a" 3]
def art1_49a_afgeven (nederlander gegevensGeverifieerd : Bool) (h : Huwelijksvoornemen) : Bool := nederlander && gegevensGeverifieerd && h.magTrouwen

/-- Een tijdstip: de dag en de minuut van die dag. -/
@[artikel "1:49a" 4]
structure Afgiftetijdstip where
  dag : Dag
  minuut : Nat
  deriving DecidableEq, Repr

/-- Is `a` eerder dan `b`? -/
@[artikel "1:49a" 4]
def Afgiftetijdstip.voor (a b : Afgiftetijdstip) : Bool := decide (a.dag < b.dag) || (a.dag == b.dag && decide (a.minuut < b.minuut))

/-- Art. 1:49a lid 4: de verklaring is, "te rekenen van het tijdstip van afgifte, gedurende zes maanden geldig". Zij vervalt dus op hetzelfde uur, zes maanden later. -/
@[artikel "1:49a" 4]
def art1_49a_geldig (afgifte op : Afgiftetijdstip) : Bool := !op.voor afgifte && op.voor { afgifte with dag := Kalender.maandenLater afgifte.dag 6 }

/-- **Een verklaring van 10 januari, twee uur 's middags, is op 10 juli om tien uur 's ochtends nog geldig en om twee uur niet meer.** Een attestatie de vita van dezelfde dag, die telt vanaf de "datum" van
afgifte, is die hele dag niet meer geldig (art. 1:19k lid 3). -/
theorem art1_49a_tijdstip :
    let januari := Datum.nr ⟨2026, 1, 10⟩
    let juli := Datum.nr ⟨2026, 7, 10⟩
    art1_49a_geldig ⟨januari, 840⟩ ⟨juli, 600⟩ = true ∧ art1_49a_geldig ⟨januari, 840⟩ ⟨juli, 840⟩ = false ∧ art1_49a_geldig ⟨januari, 840⟩ ⟨januari, 840⟩ = true ∧
      art1_49a_geldig ⟨januari, 840⟩ ⟨januari, 839⟩ = false ∧ art1_19k_geldig januari juli = false := by decide +kernel

/-! ## Stuiting (art. 1:50–1:57) -/

/-- Art. 1:50 en 1:53: gronden om te stuiten. -/
@[artikel "1:50", artikel "1:53" 1, artikel "1:53" 2, artikel "1:53" 3]
inductive Stuitingsgrond where
  /-- Er is een beletsel van art. 1:31–1:42. -/
  | beletsel (b : Huwelijksbeletsel)
  /-- Niet allebei vrij, of dwang. -/
  | geenVrijeToestemming
  /-- Gericht op toelating tot Nederland. -/
  | schijnhuwelijk
  /-- Art. 1:51 lid 2: de ander staat onder curatele en het huwelijk brengt klaarblijkelijk ongeluk. -/
  | ongeluk
  deriving DecidableEq, Repr

/-- Wie wil stuiten. -/
@[artikel "1:51" 1, artikel "1:52", artikel "1:53"]
inductive Opposant where
  | bloedverwant (v : Verwantschap)
  | curator
  /-- Art. 1:52: de huidige echtgenoot of geregistreerde partner van een van beiden. -/
  | huidigePartner
  | openbaarMinisterie
  | ander
  deriving DecidableEq, Repr

/-- Beletselen waarbij het openbaar ministerie moet stuiten (art. 1:53 lid 1: art. 1:31–1:33, 1:41 en 1:42). -/
@[artikel "1:53" 1]
def Huwelijksbeletsel.omMoetStuiten : Huwelijksbeletsel → Bool
  | .leeftijd | .stoornis | .alGehuwd | .naasteVerwant | .alGeregistreerd => true
  | _ => false

/-- Beletselen waarbij de ambtenaar niet mag meewerken, ook zonder stuiting (art. 1:57: ook art. 1:41a). -/
@[artikel "1:57"]
def Huwelijksbeletsel.ambtenaarWeigert : Huwelijksbeletsel → Bool
  | .verreVerwant => true
  | b => b.omMoetStuiten

/-- **Een ontbrekende toestemming bij curatele staat in geen van beide lijsten.** Art. 1:37 en 1:38 verbieden dat huwelijk, maar art. 1:53 verplicht het openbaar ministerie niet te
stuiten en art. 1:57 verbiedt de ambtenaar niet mee te werken. Verder is de lijst van de ambtenaar alleen art. 1:41a langer. -/
theorem art1_57_curateleOntbreekt :
    (∀ b : Huwelijksbeletsel, b.ambtenaarWeigert = (b.omMoetStuiten || b == .verreVerwant)) ∧
      Huwelijksbeletsel.toestemmingCurateleToestand.ambtenaarWeigert = false ∧ Huwelijksbeletsel.toestemmingCurateleToestand.omMoetStuiten = false := by
  refine ⟨fun b => ?_, rfl, rfl⟩; cases b <;> rfl

/-- Art. 1:51–1:53: mag deze persoon op deze grond stuiten? Familie in de rechte lijn, broers, zussen en curatoren bij een beletsel of dreigend ongeluk; de huidige partner
wegens dat huwelijk of partnerschap; het openbaar ministerie bij schijn of dwang alleen met machtiging van de rechtbank (lid 4). -/
@[artikel "1:51" 1, artikel "1:51" 2, artikel "1:52", artikel "1:53" 1, artikel "1:53" 2, artikel "1:53" 3, artikel "1:53" 4]
def Opposant.magStuiten (g : Stuitingsgrond) (machtigingRechtbank : Bool) : Opposant → Bool
  | .bloedverwant v => (v.rechteLijn || v.broerOfZus) && (match g with | .beletsel _ | .ongeluk => true | _ => false)
  | .curator => match g with | .beletsel _ | .ongeluk => true | _ => false
  | .huidigePartner => g == .beletsel .alGehuwd || g == .beletsel .alGeregistreerd
  | .openbaarMinisterie => match g with
    | .beletsel b => b.omMoetStuiten
    | .geenVrijeToestemming | .schijnhuwelijk => machtigingRechtbank
    | .ongeluk => false
  | .ander => false

/-- **Een moeder die weet dat haar dochter wordt gedwongen, kan het huwelijk niet zelf stuiten.** Dwang is een stuitingsgrond (art. 1:50), maar art. 1:51 geeft familie de
bevoegdheid alleen bij een beletsel of dreigend ongeluk; alleen het openbaar ministerie kan het, met machtiging. -/
theorem art1_51_dwang (o : Opposant) (m : Bool) (h : o.magStuiten .geenVrijeToestemming m = true) : o = .openbaarMinisterie ∧ m = true := by
  cases o <;> simp_all [Opposant.magStuiten]

/-- Art. 1:54: een akte, betekend aan de ambtenaar van de gemeente van het huwelijk, met gekozen woonplaats daar, de gronden en de hoedanigheid, op straffe van
nietigheid. De partij krijgt onverwijld een afschrift (lid 3), maar daaraan hangt geen nietigheid. -/
@[artikel "1:54" 1, artikel "1:54" 2, artikel "1:54" 3]
def art1_54_geldig (betekendAanAmbtenaar woonplaatsGekozen grondenVermeld hoedanigheidVermeld : Bool) (_afschriftAanPartij : Bool) : Bool :=
  betekendAanAmbtenaar && woonplaatsGekozen && grondenVermeld && hoedanigheidVermeld

/-- Art. 1:55: hoe een stuiting verdwijnt. -/
@[artikel "1:55"]
inductive Opheffing where
  | betekendeAkte
  | verklaringBijAmbtenaar (inPersoon : Bool)
  | verklaringBijNotaris
  | beschikking (krachtVanGewijsde : Bool)
  deriving DecidableEq, Repr

@[artikel "1:55"]
def Opheffing.geldig : Opheffing → Bool
  | .betekendeAkte | .verklaringBijNotaris => true
  | .verklaringBijAmbtenaar p => p
  | .beschikking g => g

/-- Art. 1:56: is een huwelijk ondanks een lopende stuiting gesloten, dan wordt het nietig verklaard als de stuiting gegrond was en de opposant het geding voortzet. -/
@[artikel "1:56"]
def art1_56_nietig (stuitingOpgehevenVooraf voortgezetDoorOpposant gegrond : Bool) : Bool := !stuitingOpgehevenVooraf && voortgezetDoorOpposant && gegrond

/-! ## De voltrekking (art. 1:58–1:68) -/

/-- Art. 1:58: vóór de voltrekking kijkt de ambtenaar opnieuw naar het verblijfsrecht. Zonder sterk verblijfsrecht weigert hij als hij een schijnhuwelijk ziet (art. 1:18c lid
2). -/
@[artikel "1:58" 1, artikel "1:58" 2]
def art1_58_weigeren (beidenSterkVerblijfsrecht oordeelSchijnhuwelijk : Bool) : Bool := !beidenSterkVerblijfsrecht && oordeelSchijnhuwelijk

/-- **Wie een asielvergunning heeft, heeft hier geen sterk verblijfsrecht**: art. 1:44, 1:25 lid 4 en 1:58 noemen art. 8 onder b, d of e, niet onder c. Wel mag
zijn buitenlandse akte worden ingeschreven (art. 1:25 lid 1: onder c en d). -/
theorem art1_58_asielvergunning :
    let v : Vreemdelingenwet2000.Verblijf := { status := .andere, vergunningen := [{ soort := .asiel, vanaf := 0, tot := some 10 }] }
    sterkVerblijfsrecht false v 5 = false ∧ ({ isOfWasNederlander := false, verblijf := v } : Aktebetrokkene).asielstatus 5 = true := by decide

/-- De voltrekking zelf. -/
@[artikel "1:63" 1, artikel "1:64", artikel "1:65", artikel "1:66", artikel "1:67" 1]
structure Voltrekking where
  openbaar : Bool := true
  /-- Ten overstaan van de ambtenaar van de aangewezen gemeente. -/
  bevoegdeAmbtenaar : Bool := true
  /-- Aantal meerderjarige getuigen. -/
  getuigen : Nat
  /-- Art. 1:64: in een bijzonder huis binnen de gemeente, wegens een bewezen beletsel om naar het gemeentehuis te gaan. -/
  bijzonderHuis : Bool := false
  wettigBeletselBewezen : Bool := false
  /-- Allebei in persoon (art. 1:65), of met een gevolmachtigde bij authentieke akte en vergunning van de minister (art. 1:66). -/
  inPersoon : Bool := true
  gevolmachtigdeMetVergunning : Bool := false
  /-- Allebei verklaard dat zij elkaar tot echtgenoot aannemen en de plichten van het huwelijk zullen vervullen (art. 1:67 lid 1). -/
  verklaringen : Bool := true
  /-- Art. 1:63 lid 2: bij een elektronische melding is de identiteit uiterlijk nu aangetoond. -/
  identiteitAangetoond : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:63 en 1:64: het aantal getuigen: twee tot en met vier in het gemeentehuis, zes in een bijzonder huis. De tekst zegt "zes", zonder "ten minste"; het model leest precies
zes. -/
@[artikel "1:63" 1, artikel "1:64"]
def Voltrekking.genoegGetuigen (v : Voltrekking) : Bool :=
  if v.bijzonderHuis then v.getuigen == 6 else decide (2 ≤ v.getuigen) && decide (v.getuigen ≤ 4)

/-- Art. 1:63–1:67: is het huwelijk volgens de regels voltrokken? Daarna verklaart de ambtenaar partijen verbonden en maakt hij de akte op (art. 1:67 lid 2). -/
@[artikel "1:63" 1, artikel "1:63" 2, artikel "1:64", artikel "1:65", artikel "1:66", artikel "1:67" 1, artikel "1:67" 2]
def Voltrekking.volgensRegels (v : Voltrekking) : Bool :=
  v.openbaar && v.bevoegdeAmbtenaar && v.genoegGetuigen && (!v.bijzonderHuis || v.wettigBeletselBewezen) && (v.inPersoon || v.gevolmachtigdeMetVergunning) &&
    v.verklaringen && v.identiteitAangetoond

/-- **Geen aantal getuigen past zowel in het gemeentehuis als aan een ziekbed.** -/
theorem art1_64_andereGetuigen (v : Voltrekking) :
    ({ v with bijzonderHuis := true } : Voltrekking).genoegGetuigen = true → ({ v with bijzonderHuis := false } : Voltrekking).genoegGetuigen = false := by
  simp [Voltrekking.genoegGetuigen]; omega

/-- Is een document genoeg om de identiteit aan te tonen (art. 1:63 lid 2)? -/
@[artikel "1:63" 2]
def art1_63_identiteit (elektronischGemeld : Bool) (d : WetOpDeIdentificatieplicht.Document) : Bool :=
  !elektronischGemeld || WetOpDeIdentificatieplicht.art1_identiteitsbewijs d

/-- Mag er nu getrouwd worden? Geen beletsel, geen openstaande stuiting, binnen het venster en geen weigering wegens schijn. -/
@[artikel "1:56", artikel "1:57"]
def magVoltrekken (h : Huwelijksvoornemen) (gemeld : Dag) (vrijstelling : Bool) (openstaandeStuiting schijn : Bool) : Bool :=
  h.magTrouwen && !openstaandeStuiting && !schijn && binnenHuwelijksvenster gemeld h.op.nr vrijstelling

/-- Art. 1:68 lid 1: een kerkelijke plechtigheid mag pas na het burgerlijke huwelijk. -/
@[artikel "1:68" 1]
def art1_68_plechtigheidMag (burgerlijkHuwelijkAangetoond : Bool) : Bool := burgerlijkHuwelijkAangetoond

/-- Art. 1:68 lid 2: wie door een religieuze verbintenis is gebonden, moet op verzoek meewerken aan het einde ervan, tenzij dat door zwaarwegende belangen in redelijkheid
niet kan worden gevergd. -/
@[artikel "1:68" 2]
def art1_68_lid2_meewerken (andereVerzoekt zwaarwegendeBelangen : Bool) : Bool := andereVerzoekt && !zwaarwegendeBelangen

end Wetgeving.BurgerlijkWetboek
