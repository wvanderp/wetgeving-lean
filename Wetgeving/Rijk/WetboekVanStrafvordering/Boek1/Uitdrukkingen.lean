import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Strafmaat
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Opsporingsambtenaren
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.VoorlopigeHechtenis

/-!
# Wetboek van Strafvordering, Boek 1, titel VI: betekenis van uitdrukkingen (art. 127–138h)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.

Hier staan ook de bouwstenen waarmee de andere modules rekenen: termijnen (art. 130, 135a en 136) en het feit waarvan iemand
wordt verdacht (`Feit`). Art. 129, 136b lid 1 en 138d verwijzen naar het Wetboek van Strafrecht en staan in
`Boek1/UitdrukkingenStrafrecht.lean`.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (Feitsoort Strafbedreiging jaar maand)

/-! ## Art. 130, 135a en 136: termijnen -/

/-- Art. 136 lid 1: "onder maand wordt verstaan een tijd van dertig dagen". -/
@[artikel "136" 1]
def art136_maand (n : Nat) : Nat := 30 * n

/-- Art. 136 lid 1: "onder dag … een tijd van vierentwintig uren". -/
@[artikel "136" 1]
def art136_dagInUren (n : Nat) : Nat := 24 * n

/-- Hetzelfde begrip maand als in art. 88 Sr. -/
theorem art136_alsStrafrecht (n : Nat) : art136_maand n = maand n := rfl

/-- **De laatste dag van een termijn om iets te doen**, zoals een rechtsmiddel instellen: zoveel dagen na `na`, met de
correctie van de Algemene termijnenwet. -/
def uitersteDag (na : Dag) (dagen : Nat) : Dag := (AlgemeneTermijnenwet.einddag na (.dagen dagen)).getD (na + dagen)

/-- Een handeling op dag `op` valt binnen de termijn. -/
def tijdig (na : Dag) (dagen : Nat) (op : Dag) : Bool := decide (op ≤ uitersteDag na dagen)

/-- Art. 130: "vrije dagen": tussen twee dagen tellen de dagen van begin en einde niet mee. -/
@[artikel "130"]
def art130_vrijeDagen (van tot : Dag) : Nat := tot - van - 1

/-- Art. 135a lid 1: op welke termijnen de Algemene termijnenwet niet van toepassing is. `46`: de duur van het bevel dat het
verkeer met de raadsman beperkt. De tekst noemt "artikel 46, eerste lid, tweede volzin", maar die zin is er niet; de duur staat
in lid 2. Het model leest art. 46 lid 2. -/
@[artikel "135a" 1]
def art135a_zonderTermijnenwet : List String := ["46", "345", "379", "396"]

/-- Art. 135a lid 2: termijnen die van een tijdstip terugrekenen (art. 1 lid 2 Algemene termijnenwet). -/
@[artikel "135a" 2]
def art135a_terugrekenen : List String := ["265", "370", "398"]

/-- Art. 136 lid 2: de algemeen erkende feestdagen zijn die van art. 3 Algemene termijnenwet, met de gelijkgestelde dagen. -/
@[artikel "136" 2]
def art136_feestdag (d : Dag) : Bool := AlgemeneTermijnenwet.isFeestdag d || AlgemeneTermijnenwet.isGelijkgesteld d

set_option maxRecDepth 8000 in
/-- **Een maand is dertig dagen, dus drie maanden is korter dan een kwartaal.** Van 1 juli tot 1 oktober zijn het er
tweeënnegentig. -/
example : Datum.nr ⟨2024, 7, 1⟩ + art136_maand 3 < Kalender.maandenLater (Datum.nr ⟨2024, 7, 1⟩) 3 := by decide

/-! ## Een feit waarvan iemand wordt verdacht -/

/-- Een strafbaar feit, met wat het wetboek erover vraagt: is het een misdrijf, waar staat het en welke straf is bedreigd. -/
structure Feit where
  soort : Feitsoort := .misdrijf
  plaats : Art67_Misdrijf
  straf : Strafbedreiging
  deriving DecidableEq, Repr

/-- De bedreigde gevangenisstraf in maanden; 0 als er geen op staat. -/
def Feit.maanden (f : Feit) : Nat := ((f.straf.gevangenisstraf.map (·.maximum)).getD 0) / 30

/-- Een misdrijf waarop "naar de wettelijke omschrijving een gevangenisstraf van `n` jaren of meer" is gesteld. -/
def Feit.jarenOfMeer (f : Feit) (n : Nat) : Bool := f.soort == .misdrijf && f.straf.jarenOfMeer n

/-- "Een misdrijf als omschreven in artikel 67, eerste lid". -/
@[artikel "67" 1]
def Feit.voorlopigeHechtenis (f : Feit) : Bool := f.soort == .misdrijf && art67_lid1_toegelaten f.plaats f.maanden

/-- **Vier jaar is genoeg.** Waar vier jaar of meer op staat, is voorlopige hechtenis toegelaten, ook buiten de lijst van
art. 67 lid 1 onder b en c. -/
theorem Feit.voorlopigeHechtenis_vierJaar (f : Feit) (h : f.jarenOfMeer 4 = true) : f.voorlopigeHechtenis = true := by
  obtain ⟨s, p, ⟨a, b, g⟩⟩ := f
  cases g with
  | none => simp [Feit.jarenOfMeer, Strafbedreiging.jarenOfMeer] at h
  | some g =>
    simp only [Feit.jarenOfMeer, Strafbedreiging.jarenOfMeer, Bool.and_eq_true, Option.any_some] at h
    have h1 : 1440 ≤ g.maximum := of_decide_eq_true h.2
    have h2 : decide (48 ≤ g.maximum / 30) = true := decide_eq_true (by omega)
    simp only [Feit.voorlopigeHechtenis, art67_lid1_toegelaten, Feit.maanden, Option.map_some, Option.getD_some, h.1,
      Bool.true_and]
    exact (Bool.or_eq_true _ _).mpr (Or.inl h2)

/-! ## Art. 127–129 en 131–133: personen en fasen -/

/-- Art. 127: opsporingsambtenaar is ieder die met de opsporing van dit strafbare feit is belast (art. 141 en 142). -/
@[artikel "127"]
def art127_opsporingsambtenaar {F : Type} (functie : Art141_Functie) (boa : Option (Boa F)) (f : F) : Bool :=
  art141_opsporingsambtenaar functie || boa.any (art142_opsporingsbevoegd · f)

/-- Art. 127a: "Onze Minister" is de minister van Justitie en Veiligheid. -/
@[artikel "127a"]
def art127a_onzeMinister : String := "Minister van Justitie en Veiligheid"

/-- Wanneer het feit is ontdekt (art. 128). -/
@[artikel "128" 1]
inductive Ontdekking where
  | tijdensHetBegaan
  | terstondNaHetBegaan
  | later
  deriving DecidableEq, Repr

/-- Art. 128: is er nog sprake van ontdekking op heterdaad? `kortNaOntdekking`: open norm, "niet langer … dan kort na het feit
dier ontdekking". -/
@[artikel "128" 1, artikel "128" 2]
def art128_heterdaad (o : Ontdekking) (kortNaOntdekking : Bool) : Bool := o != .later && kortNaOntdekking

/-- Art. 131: ouders zijn alleen de ouders die het gezag over de minderjarige uitoefenen. -/
@[artikel "131"]
def art131_ouder (ouder oefentGezagUit : Bool) : Bool := ouder && oefentGezagUit

/-- Een verhoor op afstand (art. 131a). -/
@[artikel "131a"]
structure Videoconferentie where
  /-- Lid 1: een algemene maatregel van bestuur zondert het geval uit. -/
  uitgezonderd : Bool
  /-- Lid 1: een directe beeld- en geluidsverbinding. -/
  directeVerbinding : Bool
  /-- Lid 2: de te horen persoon of zijn raadsman, en zo nodig de officier, konden hun mening geven. -/
  meningGevraagd : Bool
  /-- Lid 2: wie het horen leidt, besliste daartoe met oog voor het belang van het onderzoek. -/
  beslissingLeider : Bool
  /-- Lid 4: de techniek voldoet aan de eisen bij of krachtens algemene maatregel van bestuur. -/
  techniekVoldoet : Bool
  deriving DecidableEq, Repr

/-- Art. 131a: telt een videogesprek als horen, verhoren of ondervragen? Tegen de keuze voor video staat geen afzonderlijk
rechtsmiddel open (lid 3). -/
@[artikel "131a" 1, artikel "131a" 2, artikel "131a" 3, artikel "131a" 4]
def Videoconferentie.geldtAlsHoren (v : Videoconferentie) : Bool :=
  !v.uitgezonderd && v.directeVerbinding && v.meningGevraagd && v.beslissingLeider && v.techniekVoldoet

/-- Art. 131b: wie bijstand van een tolk nodig heeft: wie de taal niet beheerst, maar ook wie niet of zeer gebrekkig kan horen
of spreken. -/
@[artikel "131b"]
def art131b_tolk (beheerstNederlandsOnvoldoende kanNietHorenOfSpreken : Bool) : Bool :=
  beheerstNederlandsOnvoldoende || kanNietHorenOfSpreken

/-- Art. 132: het voorbereidende onderzoek gaat aan de behandeling op de terechtzitting vooraf. -/
@[artikel "132"]
def art132_voorbereidendOnderzoek (dag aanvangTerechtzitting : Dag) : Bool := decide (dag < aanvangTerechtzitting)

/-- Art. 132a: opsporing is onderzoek naar strafbare feiten, onder gezag van de officier van justitie, om strafvorderlijke
beslissingen te nemen. -/
@[artikel "132a"]
def art132a_opsporing (verbandMetStrafbareFeiten gezagOfficier doelStrafvorderlijkeBeslissing : Bool) : Bool :=
  verbandMetStrafbareFeiten && gezagOfficier && doelStrafvorderlijkeBeslissing

/-- De vormen van vrijheidsbeneming vóór de uitspraak. -/
@[artikel "133"]
inductive Vrijheidsbeneming where
  | staandehouding
  | aanhouding
  | ophoudenVoorOnderzoek
  | inverzekeringstelling
  | bewaring
  | gevangenneming
  | gevangenhouding
  deriving DecidableEq, Repr

/-- Art. 133: voorlopige hechtenis is de vrijheidsbeneming door een bevel van bewaring, gevangenneming of gevangenhouding.
Ophouden voor onderzoek en inverzekeringstelling horen daar niet bij. -/
@[artikel "133"]
def Vrijheidsbeneming.voorlopigeHechtenis : Vrijheidsbeneming → Bool
  | .bewaring | .gevangenneming | .gevangenhouding => true
  | _ => false

/-! ## Art. 134 en 135: beslag en einde van de zaak -/

/-- Wat het beslag beëindigt (art. 134 lid 2). -/
@[artikel "134" 2]
inductive EindeBeslag where
  /-- a: teruggave, of uitbetaling van de waarde. -/
  | teruggaveOfWaarde
  /-- b: de last van art. 116 lid 2 onder c. -/
  | lastVerbeurdOfOnttrokken
  /-- c: de machtiging van art. 117. -/
  | machtiging117 (omBaatVervreemd : Bool)
  /-- d: de bewaring van art. 118 lid 3 is door tijdsverloop geëindigd. -/
  | bewaringVerstreken (omBaatVervreemd : Bool)
  deriving DecidableEq, Repr

/-- Art. 134 lid 1: beslag is het onder zich nemen of houden van een voorwerp voor de strafvordering. -/
@[artikel "134" 1]
def art134_inbeslagneming (onderZichNemenOfHouden tenBehoeveVanStrafvordering : Bool) : Bool :=
  onderZichNemenOfHouden && tenBehoeveVanStrafvordering

/-- Art. 134 lid 2: is het beslag geëindigd? Na verkoop loopt het door, op de opbrengst. Teruggave omvat ook de
formaliteiten (lid 3). -/
@[artikel "134" 2, artikel "134" 3]
def EindeBeslag.geeindigd : EindeBeslag → Bool
  | .teruggaveOfWaarde | .lastVerbeurdOfOnttrokken => true
  | .machtiging117 baat | .bewaringVerstreken baat => !baat

/-- Art. 135: een zaak geldt als geëindigd, ook al kunnen nieuwe bezwaren haar volgens art. 255 heropenen. -/
@[artikel "135"]
def art135_geeindigd (geeindigd _heropeningMogelijk : Bool) : Bool := geeindigd

/-! ## Art. 136a en 136b: varen en vliegen -/

/-- Iemand aan boord van een schip, luchtvaartuig of installatie (art. 136a). -/
@[artikel "136a" 1]
inductive AanBoord where
  /-- Gezagvoerder van een Nederlands (zeevissers)schip, of zijn vervanger. -/
  | gezagvoerderSchip
  | scheepsofficierOfGezel
  | anderOpSchip
  /-- Leidinggevende op een installatie ter zee; `aangewezen`: aangewezen bij koninklijk besluit. -/
  | leidingInstallatie (aangewezen : Bool)
  | anderOpInstallatie (aangewezen : Bool)
  | gezagvoerderLuchtvaartuig
  /-- Lid 4: bevelhebber van een Nederlands oorlogsschip of militair luchtvaartuig. -/
  | bevelhebberMilitair
  deriving DecidableEq, Repr

/-- Art. 136a lid 1 en 2: wie schipper is. -/
@[artikel "136a" 1, artikel "136a" 2]
def AanBoord.schipper : AanBoord → Bool
  | .gezagvoerderSchip => true
  | .leidingInstallatie aangewezen => aangewezen
  | _ => false

/-- Art. 136a lid 3: de omschrijving geldt niet als uit een andere bepaling een andere betekenis blijkt; `anders`: wat daar dan geldt. -/
@[artikel "136a" 3]
def art136a_lid3_betekenis (hier : Bool) (anders : Option Bool) : Bool := anders.getD hier

/-- Art. 136a lid 1 en 2: opvarende is ieder ander aan boord, ook wie het schip buiten Europa tijdens de reis even verlaat. -/
@[artikel "136a" 1, artikel "136a" 2]
def AanBoord.opvarende : AanBoord → Bool
  | .scheepsofficierOfGezel | .anderOpSchip => true
  | .anderOpInstallatie aangewezen => aangewezen
  | _ => false

/-- Art. 136a lid 1: schepeling is alleen de scheepsofficier of scheepsgezel. -/
@[artikel "136a" 1]
def AanBoord.schepeling : AanBoord → Bool
  | .scheepsofficierOfGezel => true
  | _ => false

/-- Art. 136a lid 4: commandant is de bevelhebber van een oorlogsschip of militair luchtvaartuig. -/
@[artikel "136a" 4]
def AanBoord.commandant (a : AanBoord) : Bool := a == .bevelhebberMilitair

/-- Niemand is tegelijk schipper en opvarende. -/
theorem AanBoord.schipperGeenOpvarende (a : AanBoord) (h : a.schipper = true) : a.opvarende = false := by
  cases a <;> simp_all [AanBoord.schipper, AanBoord.opvarende]

/-- Art. 136b lid 2: installatie ter zee: buiten het rechtsgebied van een rechtbank, op de bodem van de territoriale zee of van
het Nederlandse continentale plat. -/
@[artikel "136b" 2]
def art136b_installatieTerZee (buitenRechtsgebied bodemTerritorialeZee bodemContinentaalPlat : Bool) : Bool :=
  buitenRechtsgebied && (bodemTerritorialeZee || bodemContinentaalPlat)

/-! ## Art. 137–138h: stukken, beslissingen en communicatie -/

/-- Art. 137: kennisneming van processtukken omvat stukken op gegevensdragers. -/
@[artikel "137"]
def art137_processtuk (opPapier opGegevensdrager : Bool) : Bool := opPapier || opGegevensdrager

/-- Wat een rechter kan beslissen (art. 138). -/
@[artikel "138"]
inductive Beslissing where
  /-- Niet op de terechtzitting gegeven. -/
  | buitenTerechtzitting
  /-- Schorsing der vervolging, onbevoegdheid, niet-ontvankelijkheid of nietigheid van de dagvaarding. -/
  | voorvraagOpTerechtzitting
  /-- Na afloop van het gehele onderzoek op de terechtzitting, over de zaak. -/
  | overDeZaak
  /-- Een andere beslissing op de terechtzitting, zoals de afwijzing van een getuige. -/
  | tussenbeslissing
  deriving DecidableEq, Repr

/-- Art. 138: een beschikking is een beslissing buiten de terechtzitting. -/
@[artikel "138"]
def Beslissing.beschikking (b : Beslissing) : Bool := b == .buitenTerechtzitting

/-- Art. 138: een uitspraak is op de terechtzitting gegeven. -/
@[artikel "138"]
def Beslissing.uitspraak (b : Beslissing) : Bool := b != .buitenTerechtzitting

/-- Art. 138: welke uitspraken einduitspraken zijn. -/
@[artikel "138"]
def Beslissing.einduitspraak : Beslissing → Bool
  | .voorvraagOpTerechtzitting | .overDeZaak => true
  | _ => false

/-- Elke rechterlijke beslissing is óf een beschikking óf een uitspraak, en een einduitspraak is altijd een uitspraak. -/
theorem art138_verdeling (b : Beslissing) :
    b.uitspraak = !b.beschikking ∧ (b.einduitspraak = true → b.uitspraak = true) := by cases b <;> decide

/-- Waarop onderzoek van celmateriaal is gericht (art. 138a). -/
@[artikel "138a"]
inductive DNADoel where
  | profielenVergelijken
  | uiterlijkeKenmerken (vanOnbekende : Bool)
  | verwantschap
  | anders
  deriving DecidableEq, Repr

/-- Art. 138a: DNA-onderzoek is "slechts" op deze doelen gericht. Uiterlijke kenmerken alleen van een onbekende verdachte of een
onbekend slachtoffer. -/
@[artikel "138a"]
def art138a_dnaOnderzoek (doelen : List DNADoel) : Bool :=
  !doelen.isEmpty && doelen.all fun
    | .profielenVergelijken | .verwantschap => true
    | .uiterlijkeKenmerken onbekend => onbekend
    | .anders => false

/-- Art. 138b: een verkort vonnis bevat geen bewijsmiddelen en ook geen opgave daarvan. -/
@[artikel "138b"]
def art138b_verkortVonnis (bewijsmiddelen opgaveBewijsmiddelen : Bool) : Bool := !bewijsmiddelen && !opgaveBewijsmiddelen

/-- Art. 138c: een verkort proces-verbaal bevat alleen de uitspraken die niet in het vonnis staan en de aantekeningen die de wet
buiten art. 326 lid 1 en 2 verlangt. -/
@[artikel "138c"]
def art138c_verkortProcesverbaal (bevatNogIetsAnders : Bool) : Bool := !bevatNogIetsAnders

/-- Art. 138e: een elektronische handtekening bestaat uit elektronische gegevens die aan andere zijn gehecht of logisch
verbonden en die de ondertekenaar gebruikt om te tekenen. -/
@[artikel "138e"]
def art138e_elektronischeHandtekening (gehechtOfVerbonden gebruiktOmTeOndertekenen : Bool) : Bool :=
  gehechtOfVerbonden && gebruiktOmTeOndertekenen

/-- Art. 138f: ondertekend of gewaarmerkt, op papier of met een elektronische handtekening die aan de eisen voldoet. -/
@[artikel "138f"]
def art138f_ondertekend (handgeschreven elektronisch voldoetAanEisen : Bool) : Bool :=
  handgeschreven || (elektronisch && voldoetAanEisen)

/-- Art. 138g: aanbieder van een communicatiedienst: wie beroeps- of bedrijfsmatig communicatie via een geautomatiseerd werk
mogelijk maakt, of voor zo'n dienst of zijn gebruikers gegevens verwerkt of opslaat. -/
@[artikel "138g"]
def art138g_aanbieder (beroepOfBedrijf maaktCommunicatieMogelijk verwerktVoorDienst : Bool) : Bool :=
  beroepOfBedrijf && (maaktCommunicatieMogelijk || verwerktVoorDienst)

/-- Art. 138h: gebruiker is wie een overeenkomst heeft of de dienst feitelijk gebruikt. -/
@[artikel "138h"]
def art138h_gebruiker (overeenkomst feitelijkGebruik : Bool) : Bool := overeenkomst || feitelijkGebruik

/-- Hoe een getuige is afgeschermd (art. 136c en 136d). -/
@[artikel "136c", artikel "136d"]
inductive Getuigenstatus where
  | gewoon
  /-- Art. 136c: de rechter beval op grond van art. 226a dat zijn identiteit verborgen blijft. -/
  | bedreigd
  /-- Art. 136d: de rechter merkte hem op grond van art. 226m aan. -/
  | afgeschermd
  deriving DecidableEq, Repr

end Wetgeving.WetboekVanStrafvordering
