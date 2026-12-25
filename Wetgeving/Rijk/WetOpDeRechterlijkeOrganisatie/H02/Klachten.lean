import Wetgeving.Rijk.WetOpenOverheid.H05.Uitzonderingen
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Begrippen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H09.Klachtbehandeling

/-!
# Wet op de rechterlijke organisatie: klachten over rechters en gerechten (art. 13a–13g, 26, 75 lid 6, 96a en 120 lid 3–4)

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-! ## De interne klacht (art. 26, 75 lid 6, 96a en 120 lid 3) -/

/-- Wie een klachtregeling moet vaststellen. -/
@[artikel "26" 1, artikel "75" 6, artikel "96a", artikel "120" 3]
inductive Klachtinstantie where
  | gerechtsbestuur
  | hogeRaad
  | raadVoorDeRechtspraak
  /-- De procureur-generaal, gehoord de andere leden van het parket bij de Hoge Raad. -/
  | parketHogeRaad
  deriving DecidableEq, Repr

/-- Een vastgestelde klachtregeling. -/
@[artikel "26" 2, artikel "26" 5, artikel "120" 3]
structure Klachtregeling where
  instemmingRaad : Bool := false
  inStaatscourant : Bool
  anderenParketGehoord : Bool := false
  deriving DecidableEq, Repr

/-- Art. 26 lid 2 en 5, 75 lid 6, 96a en 120 lid 3: iedere regeling staat in de Staatscourant. Alleen die van een gerecht behoeft de instemming van
de Raad voor de rechtspraak. -/
@[artikel "26" 2, artikel "26" 5, artikel "75" 6, artikel "96a", artikel "120" 3]
def Klachtregeling.inOrde (r : Klachtregeling) (i : Klachtinstantie) : Bool :=
  r.inStaatscourant && (i != .gerechtsbestuur || r.instemmingRaad) && (i != .parketHogeRaad || r.anderenParketGehoord)

/-- Waar een klacht over gaat (art. 26 lid 4). -/
@[artikel "26" 4]
structure Klachtgedraging where
  /-- De klacht betreft een rechterlijke beslissing. -/
  rechterlijkeBeslissing : Bool := false
  /-- Volgens een wettelijk geregelde voorziening staat of stond een procedure bij de rechter open, of beroep tegen de uitspraak daarin. -/
  rechtsgangOpenOfGeweest : Bool := false
  deriving DecidableEq, Repr

/-- Art. 26 lid 4: klagen is niet mogelijk over een beslissing of over iets waarvoor een rechtsgang open staat of stond. -/
@[artikel "26" 4, artikel "75" 6, artikel "96a", artikel "120" 3]
def Klachtgedraging.klachtMogelijk (g : Klachtgedraging) : Bool := !g.rechterlijkeBeslissing && !g.rechtsgangOpenOfGeweest

/-- Art. 26 lid 6: afdeling 9.1.2 Awb geldt overeenkomstig. Moet de klacht worden behandeld? -/
@[artikel "26" 6, artikel "75" 6, artikel "96a", artikel "120" 3]
def art26_lid6_behandelen (g : Klachtgedraging) (k : Awb.Klacht) (b : Awb.Klachtbeletsel) : Bool :=
  g.klachtMogelijk && k.procedureGeldt && !b.nietVerplicht

/-- **Over traag beslissen kan men bij een bestuursorgaan klagen, bij een gerecht niet.** Art. 9:8 lid 1 onder d Awb maakt een uitzondering voor het
niet tijdig nemen van een besluit; art. 26 lid 4 sluit elke klacht uit waarvoor een rechtsgang openstaat. De Awb zegt bovendien dat behandelen
niet hoeft, deze wet dat klagen niet kan. -/
theorem klacht_traagheid (k : Awb.Klacht) (b : Awb.Klachtbeletsel) :
    ({ gedraging := 100, ingediend := 120, beroepKan := true, nietTijdigBesluit := true } : Awb.Klachtbeletsel).nietVerplicht = false ∧
    art26_lid6_behandelen { rechtsgangOpenOfGeweest := true } k b = false := by
  refine ⟨by decide +kernel, by simp [art26_lid6_behandelen, Klachtgedraging.klachtMogelijk]⟩

/-- Art. 26 lid 7: over wie bij een gerecht kan men naar de Nationale ombudsman? `true` betekent: titel 9.2 Awb geldt, met het gerechtsbestuur
als bestuursorgaan. -/
@[artikel "26" 7]
def ombudsmanBevoegd (i : Klachtinstantie) (f : Functionaris) : Bool :=
  i == .gerechtsbestuur && match f with
    | .gerechtsambtenaar | .buitengriffier => true
    | .rechterlijk a => a == .seniorGerechtsauditeur || a == .gerechtsauditeur || a == .rechterInOpleiding
    | _ => false

vereist WetNationaleOmbudsman art "1a" lid 2 voor ombudsmanBevoegd omdat "art. 26 lid 7: die wet geldt overeenkomstig"

/-- Kan de Hoge Raad op vordering van de procureur-generaal het gedrag beoordelen (art. 13a, 13c en 120 lid 4)? -/
@[artikel "13a" 1, artikel "13c", artikel "120" 4]
def onderzoekHogeRaad : Functionaris → Bool
  | .rechterlijk a => a.metRechtspraakBelast || a.onderdeel == 4
  | _ => false

/-- **Over ieder ambt oordeelt hooguit een van beide**: over rechters en het parket bij de Hoge Raad de Hoge Raad, over wie hen ondersteunt de
ombudsman. -/
theorem ombudsman_of_hogeRaad (i : Klachtinstantie) (f : Functionaris) (h : ombudsmanBevoegd i f = true) : onderzoekHogeRaad f = false := by
  cases f with
  | rechterlijk a => cases i <;> cases a <;> simp_all [ombudsmanBevoegd, onderzoekHogeRaad, Ambt.metRechtspraakBelast, Ambt.onderdeel]
  | _ => rfl

/-! ## De vordering bij de Hoge Raad (art. 13a–13g) -/

/-- Een verzoekschrift aan de procureur-generaal bij de Hoge Raad (art. 13a). -/
@[artikel "13a" 1, artikel "13a" 2]
structure Verzoekschrift where
  schriftelijk : Bool
  /-- Lid 1: de gedraging was jegens de verzoeker zelf. -/
  jegensVerzoeker : Bool
  /-- Lid 1: de klacht betreft een rechterlijke beslissing. -/
  rechterlijkeBeslissing : Bool
  ondertekend : Bool
  naamEnAdres : Bool
  /-- Een zo duidelijk mogelijke beschrijving van de gedraging en de klacht. -/
  beschrijving : Bool
  deriving DecidableEq, Repr

/-- Art. 13a lid 1: dit kan de procureur-generaal worden gevraagd. -/
@[artikel "13a" 1]
def Verzoekschrift.mogelijk (v : Verzoekschrift) : Bool := v.schriftelijk && v.jegensVerzoeker && !v.rechterlijkeBeslissing

/-- Art. 13a lid 2: de inhoud. Een dagtekening is hier, anders dan in art. 9:4 Awb, niet nodig. -/
@[artikel "13a" 2]
def Verzoekschrift.volledig (v : Verzoekschrift) : Bool := v.ondertekend && v.naamEnAdres && v.beschrijving

/-- Waarom de procureur-generaal niet aan het verzoek hoeft te voldoen (art. 13b lid 1). -/
@[artikel "13b" 1]
inductive Weigeringsgrond where
  /-- Onder a: het verzoekschrift voldoet niet aan art. 13a lid 2. -/
  | onvolledig
  /-- Onder b: de interne klacht kan of kon nog. -/
  | interneKlachtKanOfKon
  /-- Onder c: de interne klacht is behandeld en er is onvoldoende belang bij meer onderzoek. -/
  | interneKlachtBehandeld
  /-- Onder d: onredelijk laat. -/
  | teLaat
  /-- Onder e: hetzelfde verzoek loopt of is afgedaan, zonder nieuw feit dat tot een ander oordeel had kunnen leiden. -/
  | herhaling
  /-- Onder f: een rechtsgang staat open of is niet benut, of er is een uitspraak waartegen geen rechtsmiddel openstaat. -/
  | rechtsgang
  /-- Onder g: de procureur-generaal vordert ontslag, schorsing of een disciplinaire maatregel. -/
  | rechtspositionelevordering
  deriving DecidableEq, Repr

vereist WetRechtspositieRechterlijkeAmbtenaren art "46o" voor Weigeringsgrond omdat "art. 13b lid 1 onder g: vorderingen tot ontslag of schorsing"

/-- Wat de procureur-generaal met een verzoek kan of moet doen. -/
@[artikel "13b" 1, artikel "13b" 4]
inductive VerzoekAfloop where
  /-- Hij moet de vordering instellen. -/
  | vorderen
  /-- Hij mag weigeren. `doorzenden`: weigert hij, dan gaat het verzoek naar het gerechtsbestuur of de Hoge Raad (lid 4). -/
  | magWeigeren (doorzenden : Bool)
  deriving DecidableEq, Repr

/-- Art. 13b lid 1 en 4: zonder weigeringsgrond moet hij vorderen. -/
@[artikel "13b" 1, artikel "13b" 4]
def verzoekAfloop (gronden : List Weigeringsgrond) : VerzoekAfloop :=
  if gronden.isEmpty then .vorderen else .magWeigeren (gronden.contains .interneKlachtKanOfKon)

/-- **De klager moet eerst naar het gerecht, maar wie dat overslaat, raakt zijn klacht niet kwijt**: die wordt doorgezonden. -/
example : verzoekAfloop [.interneKlachtKanOfKon] = .magWeigeren true ∧ verzoekAfloop [.teLaat] = .magWeigeren false ∧
    verzoekAfloop [] = .vorderen := by decide

/-- Bij wie de klacht hoort: het gerecht van de betrokkene, of het parket bij de Hoge Raad. -/
@[artikel "13b" 2, artikel "13f" 3, artikel "120" 4]
inductive Beklaagde where
  | rechterBij (g : Gerecht)
  /-- `procureurGeneraalZelf`: het gaat om de procureur-generaal bij de Hoge Raad. -/
  | parketHogeRaad (procureurGeneraalZelf : Bool)
  deriving DecidableEq, Repr

/-- Art. 13a en 120 lid 4 onder a: wie vordert het onderzoek? -/
@[artikel "13a" 1, artikel "13c", artikel "120" 4]
def Beklaagde.vorderaar : Beklaagde → Ambt
  | .parketHogeRaad true => .plvProcureurGeneraalHR
  | _ => .procureurGeneraalHR

/-- Wie bij het onderzoek hoort of bericht krijgt. -/
@[artikel "13b" 2, artikel "13b" 3, artikel "13e" 3, artikel "13f" 3]
inductive Klachtdeelnemer where
  | verzoeker | betrokkene | gerechtsbestuur | presidentHogeRaad | procureurGeneraalHogeRaad
  deriving DecidableEq, Repr

/-- Art. 13b lid 2 en 3: wie de procureur-generaal inlichtingen laat geven en de uitkomst van het vooronderzoek meldt. -/
@[artikel "13b" 2, artikel "13b" 3, artikel "13c"]
def Beklaagde.vooronderzoek : Beklaagde → List Klachtdeelnemer
  | .rechterBij .hogeRaad => [.verzoeker, .betrokkene, .presidentHogeRaad]
  | .rechterBij _ => [.verzoeker, .betrokkene, .gerechtsbestuur]
  | .parketHogeRaad _ => [.verzoeker, .betrokkene]

/-- Art. 13f lid 3 en 120 lid 4 onder c: wie een afschrift van de beslissing krijgt. -/
@[artikel "13f" 3, artikel "120" 4]
def Beklaagde.afschrift : Beklaagde → List Klachtdeelnemer
  | .rechterBij .hogeRaad => [.verzoeker, .betrokkene, .presidentHogeRaad]
  | .rechterBij _ => [.verzoeker, .betrokkene, .gerechtsbestuur]
  | .parketHogeRaad _ => [.verzoeker, .betrokkene, .procureurGeneraalHogeRaad]

/-- Art. 13e lid 3: wie bij de Hoge Raad zijn zienswijze mag geven. -/
@[artikel "13e" 3]
def Beklaagde.zienswijze : Beklaagde → List Klachtdeelnemer
  | .rechterBij .hogeRaad | .parketHogeRaad _ => [.betrokkene]
  | .rechterBij _ => [.betrokkene, .gerechtsbestuur]

/-- **De verzoeker heeft bij de Hoge Raad geen recht zijn zienswijze te geven.** De Hoge Raad kán hem inlichtingen vragen (art. 13e lid 1). -/
theorem zienswijze_zonderVerzoeker (b : Beklaagde) : Klachtdeelnemer.verzoeker ∉ b.zienswijze ∧ Klachtdeelnemer.verzoeker ∈ b.afschrift := by
  rcases b with g | _
  · cases g <;> decide
  · simp [Beklaagde.zienswijze, Beklaagde.afschrift]

/-- **Een klacht over een lid van de Hoge Raad gaat naar de Hoge Raad zelf.** Een ander gerecht of college wijst de wet niet aan; alleen de vordering
komt van buiten. -/
theorem hogeRaad_oordeeltOverZichzelf : (Beklaagde.rechterBij .hogeRaad).vorderaar = .procureurGeneraalHR ∧
    onderzoekHogeRaad (.rechterlijk .presidentHR) = true := by decide

/-- Wat de Hoge Raad kan beslissen (art. 13f lid 1): een oordeel over het gedrag, en desgewenst over het gerechtsbestuur. -/
@[artikel "13f" 1, artikel "13f" 2]
structure Klachtbeslissing where
  betrokkeneBehoorlijk : Bool
  /-- `none`: het bestuur is niet beoordeeld. -/
  bestuurBehoorlijk : Option Bool := none
  schriftelijk : Bool
  gemotiveerd : Bool
  deriving DecidableEq, Repr

/-- Art. 13f lid 1 en 2: een straf of schadevergoeding noemt de wet niet; het blijft bij een oordeel. -/
@[artikel "13f" 1, artikel "13f" 2]
def Klachtbeslissing.inOrde (b : Klachtbeslissing) : Bool := b.schriftelijk && b.gemotiveerd

/-- Art. 13e lid 1 en 2: het onderzoek is in raadkamer, dus niet openbaar; de Hoge Raad kan getuigen horen, ambtshalve of op verzoek. -/
@[artikel "13e" 1, artikel "13e" 2]
def art13e_getuigenHoren (ambtshalve : Bool) (verzoekVan : Option Klachtdeelnemer) (verzoekProcureurGeneraal : Bool) : Bool :=
  ambtshalve || verzoekProcureurGeneraal || verzoekVan == some .gerechtsbestuur || verzoekVan == some .betrokkene || verzoekVan == some .verzoeker

/-- Art. 13g: het jaarverslag is openbaar, behalve wat art. 5.1 lid 1 en 2 Wet open overheid beschermt. -/
@[artikel "13g" 1, artikel "13g" 2]
def art13g_openbaar (soort : WetOpenOverheid.Informatiesoort) (belangen : List WetOpenOverheid.Belang) : Bool :=
  !WetOpenOverheid.art5_1_achterwege soort (belangen.filter fun b => WetOpenOverheid.art5_1_lid1_2_genoemd b.grond)

/-- **Het jaarverslag over klachten is opener dan andere stukken:** onevenredige benadeling van een rechter (art. 5.1 lid 5 Woo) houdt niets tegen,
zijn persoonlijke levenssfeer wel. -/
theorem art13g_geenRestgrond :
    art13g_openbaar .gewoon [⟨.onevenredigeBenadeling true, false⟩] = true ∧
      WetOpenOverheid.art5_1_achterwege .gewoon [⟨.onevenredigeBenadeling true, false⟩] = true ∧
      art13g_openbaar .gewoon [⟨.levenssfeer, false⟩] = false := by decide

end Wetgeving.WetOpDeRechterlijkeOrganisatie
