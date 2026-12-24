import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.RechtenEchtgenoten

/-!
# Burgerlijk Wetboek Boek 1, titel 7: de wettelijke gemeenschap van goederen (art. 1:93–1:113)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>

Dit is de beperkte gemeenschap. De tekst van art. 1:94 geldt voor gemeenschappen die sinds 1 januari 2018 zijn ontstaan; het overgangsrecht staat niet in Boek 1. Na de ontbinding geldt titel 7 van
Boek 3 (`art1_99_verdelingVorderen`). Verwijzingen naar Boek 4 (wettelijke rechten van de langstlevende, vereffening) wachten op dat boek.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat erin valt (art. 1:94 en 1:95) -/

/-- Hoe een echtgenoot een goed kreeg. -/
@[artikel "1:94" 2]
inductive Verkrijging where
  /-- Al vóór het huwelijk van beiden samen. -/
  | voorafGezamenlijk
  /-- Al vóór het huwelijk van een van beiden. -/
  | voorafEigen
  /-- Tijdens het huwelijk gekocht, verdiend of anders dan om niet verkregen. `eigenAandeel` van `tegenprestatie` kwam uit eigen vermogen. -/
  | tijdensTegenBetaling (eigenAandeel tegenprestatie : Nat)
  /-- Onder a: erfenis, legaat, last of gift. -/
  | erfenisOfGift
  /-- Lid 3 onder a: een gift van een gemeenschapsgoed aan de andere echtgenoot. -/
  | giftVanEchtgenootUitGemeenschap
  /-- Onder b en c: pensioenrechten onder de Wet verevening pensioenrechten bij scheiding, en wettelijke rechten uit Boek 4. -/
  | pensioenOfBoek4
  /-- Lid 6: vrucht van, betaling op of vergoeding voor een eigen goed. -/
  | uitEigenGoed
  /-- Verkregen na de ontbinding. -/
  | naOntbinding
  deriving DecidableEq, Repr

/-- Wat een erflater of gever erbij heeft bepaald. -/
@[artikel "1:94" 3, artikel "1:94" 4]
inductive Clausule where
  | geen
  /-- Lid 4: het valt buiten de gemeenschap, ook tegen de huwelijkse voorwaarden in. -/
  | uitsluiting
  /-- Lid 3 onder b: het valt in de gemeenschap. -/
  | insluiting
  deriving DecidableEq, Repr

/-- Een goed van een van de echtgenoten. -/
structure Huwelijksgoed where
  verkrijging : Verkrijging
  clausule : Clausule := .geen
  /-- Lid 5: zo bijzonder verknocht dat die verknochtheid zich tegen de gemeenschap verzet. -/
  verknocht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:95 lid 1: een gekocht goed blijft privé als meer dan de helft uit eigen vermogen is betaald. -/
@[artikel "1:95" 1]
def art1_95_prive (eigenAandeel tegenprestatie : Nat) : Bool := decide (tegenprestatie < 2 * eigenAandeel)

/-- **Art. 1:94 en 1:95: valt dit goed in de gemeenschap?** `voorwaardenOokErfenis`: huwelijkse voorwaarden brengen erfenissen en giften in de gemeenschap (lid 4). -/
@[artikel "1:94" 1, artikel "1:94" 2, artikel "1:94" 3, artikel "1:94" 4, artikel "1:94" 5, artikel "1:94" 6, artikel "1:95" 1]
def Huwelijksgoed.inGemeenschap (g : Huwelijksgoed) (voorwaardenOokErfenis : Bool := false) : Bool :=
  !g.verknocht && match g.verkrijging with
    | .voorafGezamenlijk | .giftVanEchtgenootUitGemeenschap => true
    | .voorafEigen | .pensioenOfBoek4 | .uitEigenGoed | .naOntbinding => false
    | .tijdensTegenBetaling e t => !art1_95_prive e t
    | .erfenisOfGift => match g.clausule with
      | .uitsluiting => false
      | .insluiting => true
      | .geen => voorwaardenOokErfenis

/-- **De uitsluitingsclausule wint van de huwelijkse voorwaarden** (lid 4). -/
theorem art1_94_lid4_uitsluiting (k v : Bool) : (⟨.erfenisOfGift, .uitsluiting, k⟩ : Huwelijksgoed).inGemeenschap v = false := by
  cases k <;> rfl

/-- **Precies de helft is niet genoeg**: een huis dat voor de helft met eigen geld is betaald, is van de gemeenschap; één euro meer en het is privé. Andersom levert de bijdrage een vergoeding op. -/
theorem art1_95_helft (t : Nat) : art1_95_prive t (2 * t) = false ∧ (0 < t → art1_95_prive (t + 1) (2 * t) = true) := by
  simp [art1_95_prive]

/-- Trouwen maakt niemand meer mede-eigenaar van wat de ander al had. -/
theorem art1_94_voorafEigen (c : Clausule) (k v : Bool) : (⟨.voorafEigen, c, k⟩ : Huwelijksgoed).inGemeenschap v = false := by cases k <;> rfl

/-- Art. 1:95 lid 1 en 2: de vergoeding aan de gemeenschap (goed privé) of aan de echtgenoot (goed gemeenschappelijk), berekend als bij art. 1:87. -/
@[artikel "1:95" 1, artikel "1:95" 2]
def art1_95_vergoeding (eigenAandeel tegenprestatie waardeNu : Nat) : Nat :=
  let bijdrage := if art1_95_prive eigenAandeel tegenprestatie then tegenprestatie - eigenAandeel else eigenAandeel
  (⟨bijdrage, tegenprestatie, waardeNu, true, false⟩ : Vergoedingsrecht).vergoeding

/-- Huis van € 400.000, € 100.000 eigen geld, nu € 600.000 waard: van de gemeenschap, die € 150.000 vergoedt. Bij € 300.000 eigen geld is het privé en gaat er ook € 150.000 naar de gemeenschap. -/
example : art1_95_vergoeding 100000 400000 600000 = 150000 ∧ art1_95_vergoeding 300000 400000 600000 = 150000 := by decide

/-- Een schuld. -/
@[artikel "1:94" 7]
inductive Schuldsoort where
  /-- Van vóór het huwelijk, van beiden of over een goed van beiden. -/
  | voorafGezamenlijk
  | voorafEigen
  | tijdens
  /-- Onder a, b en c: over een privégoed, uit een nalatenschap, of uit een eigen gift. -/
  | overPrivegoed
  | uitNalatenschap
  | uitEigenGift
  deriving DecidableEq, Repr

/-- Art. 1:94 lid 5 en 7: valt de schuld in de gemeenschap? -/
@[artikel "1:94" 5, artikel "1:94" 7]
def Schuldsoort.inGemeenschap (verknocht : Bool) (s : Schuldsoort) : Bool :=
  !verknocht && match s with
    | .voorafGezamenlijk | .tijdens => true
    | _ => false

/-- Art. 1:94 lid 8 (gemeenschap) en 1:131 (geen gemeenschap): kan niemand bewijzen van wie een goed is, dan is het gemeenschappelijk, of van ieder de helft. Niet tegen schuldeisers. -/
@[artikel "1:94" 8, artikel "1:131" 1, artikel "1:131" 2]
def vermoedenGezamenlijk (eenVanBeidenBewijst tegenoverSchuldeiser : Bool) : Bool := !eenVanBeidenBewijst && !tegenoverSchuldeiser

/-- Art. 1:95a: een redelijke vergoeding aan de gemeenschap voor werk in een onderneming die er buiten valt, voor zover zij niet al is betaald. Ook bij een vennootschap of rechtspersoon waarvan de echtgenoot de
winst in overwegende mate stuurt. -/
@[artikel "1:95a" 1, artikel "1:95a" 2]
def art1_95a_vergoeding (ondernemingPrive viaRechtspersoon beschiktOverWinst : Bool) (redelijk alTenBateVanBeiden : Nat) : Nat :=
  if ondernemingPrive && (!viaRechtspersoon || beschiktOverWinst) then redelijk - alTenBateVanBeiden else 0

/-! ## Verhaal (art. 1:96–1:96b) -/

/-- Waar een schuldeiser op uitkomt. -/
@[artikel "1:96" 1, artikel "1:96" 2]
inductive Verhaalsobject where
  | gemeenschap
  | eigenGoed
  deriving DecidableEq, Repr

/-- Art. 1:96 lid 1 en 2: beide vermogens staan open, tenzij een echtgenoot voldoende goederen van het juiste vermogen aanwijst: privégoederen voor een privéschuld, gemeenschapsgoederen voor een gemeenschapsschuld. -/
@[artikel "1:96" 1, artikel "1:96" 2]
def art1_96_verhaalMogelijk (schuldInGemeenschap anderVermogenAangewezen : Bool) : Verhaalsobject → Bool
  | .gemeenschap => schuldInGemeenschap || !anderVermogenAangewezen
  | .eigenGoed => !schuldInGemeenschap || !anderVermogenAangewezen

/-- Een schuldeiser staat nooit met lege handen door een aanwijzing. -/
theorem art1_96_altijdIets (s a : Bool) : (art1_96_verhaalMogelijk s a .gemeenschap || art1_96_verhaalMogelijk s a .eigenGoed) = true := by
  cases s <;> cases a <;> rfl

/-- Art. 1:96 lid 3: van een gemeenschapsgoed krijgt een privéschuldeiser hoogstens de helft; de andere helft wordt privé van de andere echtgenoot. Eerste waarde: schuldeiser; tweede: andere echtgenoot. -/
@[artikel "1:96" 3]
def art1_96_lid3_opbrengst (opbrengst schuld : Nat) (schuldInGemeenschap : Bool) : Nat × Nat :=
  if schuldInGemeenschap then (min schuld opbrengst, 0) else (min schuld (opbrengst / 2), opbrengst - opbrengst / 2)

/-- **De andere echtgenoot houdt minstens de helft, hoe groot de privéschuld ook is.** -/
theorem art1_96_lid3_helft (o s : Nat) : o ≤ 2 * (art1_96_lid3_opbrengst o s false).2 := by simp [art1_96_lid3_opbrengst]; omega

/-- Lid 3, derde zin: overnemen kan voor de helft van de waarde, uit eigen vermogen; het goed wordt dan privé. -/
@[artikel "1:96" 3]
def art1_96_overnameprijs (waarde : Nat) : Nat := waarde - waarde / 2

/-- Art. 1:96 lid 4 en 5: is een schuld uit het verkeerde vermogen betaald, dan volgt een vergoeding: nominaal, of bij een schuld over een goed zoals bij art. 1:87. -/
@[artikel "1:96" 4, artikel "1:96" 5]
def art1_96_vergoeding (betaald : Nat) (overGoed : Option Vergoedingsrecht) : Nat := (overGoed.map (·.vergoeding)).getD betaald

/-- Art. 1:96 lid 6: wie tegen een schuldeiser zegt dat een goed niet van de gemeenschap is, moet dat bewijzen. -/
@[artikel "1:96" 6]
def art1_96_lid6_buitenVerhaal (bewezenPrive : Bool) : Bool := bewezenPrive

/-- Art. 1:96a: betaalde de gemeenschap premies voor een levensverzekering met een derde als begunstigde, dan vergoedt de echtgenoot het evenredige deel van de uitkering. -/
@[artikel "1:96a"]
def art1_96a_vergoeding (uitkering premiesGemeenschap premiesTotaal : Nat) : Nat := uitkering * premiesGemeenschap / premiesTotaal

/-- Art. 1:96b: anders afspreken mag, een eigen verplichting geeft geen vergoeding, en wat niet nauwkeurig vaststaat wordt geschat. -/
@[artikel "1:96b"]
def art1_96b_vergoeding (wettelijk : Option Nat) (afspraak : Option Nat) (nakomingEigenVerbintenis : Bool) (schatting : Nat) : Nat :=
  if nakomingEigenVerbintenis then 0 else afspraak.getD (wettelijk.getD schatting)

/-! ## Bestuur (art. 1:97) -/

/-- Wie een gemeenschapsgoed bestuurt. -/
@[artikel "1:97" 1, artikel "1:97" 2]
inductive Bestuurder where
  /-- Alleen de echtgenoot op wiens naam het staat, of die het erfde of kreeg. -/
  | tenaamgestelde
  | iederVanBeiden
  /-- Alleen de echtgenoot in wiens beroep of bedrijf het wordt gebruikt. -/
  | bedrijfsechtgenoot
  | gezamenlijk
  deriving DecidableEq, Repr

/-- Art. 1:97 lid 1 en 2: is een goed met toestemming dienstbaar gemaakt aan een bedrijf, dan bestuurt die echtgenoot bij normale bedrijfshandelingen alleen, en verder beiden samen. Geschillen beslist de rechtbank, die
de dienstbaarheid ook kan beëindigen (lid 2 en 3). -/
@[artikel "1:97" 1, artikel "1:97" 2, artikel "1:97" 3]
def art1_97_bestuur (opNaamOfGeerfd dienstbaarAanBedrijf normaleUitoefening : Bool) : Bestuurder :=
  if dienstbaarAanBedrijf then (if normaleUitoefening then .bedrijfsechtgenoot else .gezamenlijk)
  else if opNaamOfGeerfd then .tenaamgestelde else .iederVanBeiden

/-- **Mede-eigendom is geen medezeggenschap**: een auto op naam van de een valt in de gemeenschap, maar de ander kan hem niet verkopen. -/
theorem art1_97_opNaam : (⟨.tijdensTegenBetaling 0 100, .geen, false⟩ : Huwelijksgoed).inGemeenschap = true ∧ art1_97_bestuur true false true = .tenaamgestelde := by
  decide

/-! ## Ontbinding (art. 1:99–1:102) -/

/-- Art. 1:99 lid 1: waardoor de gemeenschap ophoudt, met het moment dat telt. -/
@[artikel "1:99" 1]
inductive Gemeenschapseinde where
  | overlijden (op : Dag)
  /-- b, c en d: echtscheiding, ontbinding van het partnerschap door de rechter, scheiding van tafel en bed of opheffing: het verzoek, niet de uitspraak. -/
  | verzoek (ingediend uitspraakWerkt : Dag)
  /-- e. -/
  | wederzijdsGoedvinden (overeenkomst ingeschreven : Dag)
  /-- f: de beschikking van art. 1:417 lid 1 onherroepelijk, gevolgd door een nieuw huwelijk of partnerschap. -/
  | vermissingEnNieuwHuwelijk (krachtVanGewijsde : Dag)
  /-- g: de dag van art. 1:120 lid 1. -/
  | huwelijkseVoorwaarden (werktVanaf : Dag)
  deriving DecidableEq, Repr

@[artikel "1:99" 1]
def Gemeenschapseinde.ontbondenOp : Gemeenschapseinde → Dag
  | .overlijden d | .verzoek d _ | .wederzijdsGoedvinden d _ | .vermissingEnNieuwHuwelijk d | .huwelijkseVoorwaarden d => d

/-- **De gemeenschap eindigt al bij het verzoek, het huwelijk pas bij de inschrijving**: wat daartussen wordt verdiend is privé, ook al is men nog getrouwd. -/
theorem art1_99_eerderDanHuwelijk (i u : Dag) (h : i < u) : (Gemeenschapseinde.verzoek i u).ontbondenOp < u := h

/-- Art. 1:99 lid 2: kan de ontbinding aan een derde worden tegengeworpen? Bij b–e alleen als hij het wist of als het verzoek of de overeenkomst in het huwelijksgoederenregister stond. -/
@[artikel "1:99" 2]
def Gemeenschapseinde.tegenDerde (derdeOnkundig ingeschrevenInRegister : Bool) : Gemeenschapseinde → Bool
  | .verzoek .. | .wederzijdsGoedvinden .. => !derdeOnkundig || ingeschrevenInRegister
  | _ => true

/-- Art. 1:99 lid 3: leidt het verzoek nergens meer toe, dan is de gemeenschap geacht te zijn doorgelopen, tenzij er intussen een andere grond is. Lid 4: verdeling kan al bij het verzoek worden gevorderd
(`art1_99_verdelingVorderen`). -/
@[artikel "1:99" 3, artikel "1:99" 4]
def art1_99_lid3_doorgelopen (kanNietMeerLeiden andereGrond : Bool) : Bool := kanNietMeerLeiden && !andereGrond

/-- Art. 1:99 lid 4 met art. 3:178 en 3:189: een echtgenoot kan verdeling vorderen zodra de gemeenschap is ontbonden, en samen met het verzoek dat haar ontbindt al eerder. -/
@[artikel "1:99" 4]
def art1_99_verdelingVorderen (ontbonden tegelijkMetVerzoek : Bool) (uitsluitingen : List Verdelingsuitsluiting) (op : Dag) : Bool :=
  ((Gemeenschapssoort.huwelijkOfPartnerschap ontbonden).titel7 || tegelijkMetVerzoek) && Verdelingseiser.deelgenoot.kanVorderen false uitsluitingen op

/-- **Tijdens het huwelijk kan niemand verdeling van de huwelijksgemeenschap vorderen.** -/
theorem art1_99_tijdensHuwelijk (us : List Verdelingsuitsluiting) (op : Dag) : art1_99_verdelingVorderen false false us op = false := by simp [art1_99_verdelingVorderen, Gemeenschapssoort.titel7]

/-- Art. 1:100 lid 1 en 2: het saldo per echtgenoot: ieder de helft van de goederen, en van een tekort ieder een gelijk deel (tenzij redelijkheid en billijkheid anders eisen). `aandeelEerste` is het afgesproken
aandeel van de eerste in procenten. Eerste paar: goederen na schulden; tweede paar: tekort. -/
@[artikel "1:100" 1, artikel "1:100" 2]
def art1_100_verdeling (goederen schulden : Nat) (aandeelEerste : Option Nat := none) : (Nat × Nat) × (Nat × Nat) :=
  let saldo := goederen - schulden
  let tekort := schulden - goederen
  let eerste := saldo * aandeelEerste.getD 50 / 100
  ((eerste, saldo - eerste), (tekort / 2, tekort - tekort / 2))

/-- **Een afgesproken ongelijke verdeling van het saldo verandert niets aan het tekort**: dat blijft bij helfte. -/
theorem art1_100_tekort (g s : Nat) (a : Option Nat) : (art1_100_verdeling g s a).2 = (art1_100_verdeling g s).2 := rfl

/-- Art. 1:100 lid 3: schuldeisers houden verhaal op de gemeenschap tot die is verdeeld. -/
@[artikel "1:100" 3]
def art1_100_lid3_verhaal (alVerdeeld : Bool) : Bool := !alVerdeeld

/-- Art. 1:101: wat ieder tegen de geschatte prijs mag overnemen. -/
@[artikel "1:101"]
inductive Overneembaar where
  | klerenEnKleinodien
  | beroepsEnBedrijfsmiddelen
  | familiepapierenEnGedenkstukken
  deriving DecidableEq, Repr

/-- Art. 1:102: hoeveel een schuldeiser na de ontbinding van een echtgenoot kan halen voor een gemeenschapsschuld. Was hij al aansprakelijk, dan alles; anders alleen wat hij bij de verdeling kreeg, en de vordering verjaart
samen met die op de ander. -/
@[artikel "1:102"]
def art1_102_uitwinbaar (alAansprakelijk : Bool) (schuld uitVerdeling : Nat) : Nat := if alAansprakelijk then schuld else min schuld uitVerdeling

/-- **Een scheiding maakt niemand armer dan de verdeling hem gaf** door schulden van de ander. -/
theorem art1_102_begrensd (s v : Nat) : art1_102_uitwinbaar false s v ≤ v := Nat.min_le_right ..

/-! ## Afstand (art. 1:103–1:108) -/

/-- De situatie van wie afstand van de gemeenschap wil doen. -/
@[artikel "1:104" 1, artikel "1:104" 2, artikel "1:105" 1, artikel "1:106", artikel "1:107" 1]
structure Afstand where
  einde : Gemeenschapseinde
  /-- Art. 1:104 lid 2 en 1:105: de dag waarop de langstlevende of de erfgenaam van het overlijden hoorde. -/
  bekendMetOverlijden : Option Dag := none
  /-- Art. 1:106: verlengd door de rechtbank tot en met deze dag, vóór de afloop verzocht. -/
  verlengdTot : Option Dag := none
  ingeschreven : Dag
  /-- Art. 1:107 lid 1: zich goederen aangetrokken, weggemaakt of verduisterd; dagelijks bestuur telt niet. -/
  goederenAangetrokken : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:104, 1:105 lid 1 en 1:106: de laatste dag voor de inschrijving van de akte: drie maanden na de ontbinding, of na het bekend worden van het overlijden. -/
@[artikel "1:104" 1, artikel "1:104" 2, artikel "1:105" 1, artikel "1:106"]
def Afstand.uiterlijk (a : Afstand) : Dag :=
  let vanaf := match a.einde, a.bekendMetOverlijden with
    | .overlijden d, some b => max d b
    | e, _ => e.ontbondenOp
  a.verlengdTot.getD (Kalender.maandenLater vanaf 3)

/-- Art. 1:103 lid 1, 1:104 en 1:107 lid 1: is de afstand geldig? Van dit recht kan niemand vooraf afzien. -/
@[artikel "1:103" 1, artikel "1:104" 1, artikel "1:107" 1]
def Afstand.geldig (a : Afstand) : Bool := !a.goederenAangetrokken && decide (a.ingeschreven ≤ a.uiterlijk)

/-- **De tweede zin van art. 1:104 lid 2 voegt niets toe.** Bij scheiding van tafel en bed en opheffing eindigt de termijn "drie maanden nadat het verzoek [...] is ingediend", maar volgens art. 1:99 is de gemeenschap dan al bij
dat verzoek ontbonden, zodat lid 1 dezelfde dag geeft. Voor de echtscheiding, waar het net zo gaat, zegt lid 2 niets. -/
theorem art1_104_lid2_overbodig (i u : Dag) (x : Dag) : ({ einde := .verzoek i u, ingeschreven := x } : Afstand).uiterlijk = Kalender.maandenLater i 3 := rfl

/-- **Afstand moet vaak al vóór de scheiding.** Wie na zijn verzoek vier maanden op de uitspraak wacht, is te laat. -/
theorem art1_104_voorDeUitspraak :
    ({ einde := .verzoek (Datum.nr ⟨2024, 1, 10⟩) (Datum.nr ⟨2024, 5, 10⟩), ingeschreven := Datum.nr ⟨2024, 5, 10⟩ } : Afstand).geldig = false := by decide +kernel

/-- Art. 1:103 lid 2 en 3: het deel van wie afstand doet gaat naar de ander; hij houdt alleen zijn bed en zijn kleren, en kan familiepapieren kopen. Het recht op bed en kleren gaat niet over op erfgenamen (art. 1:105 lid 2). -/
@[artikel "1:103" 2, artikel "1:103" 3, artikel "1:105" 2]
def art1_103_magTerugvorderen (bedOfKleren isErfgenaam : Bool) : Bool := bedOfKleren && !isErfgenaam

/-- Art. 1:103 lid 4 en 5, 1:107 lid 2 en 1:108 lid 2: blijft wie afstand deed aansprakelijk voor een schuld? Alleen waarvoor hij dat al was, of als hij daarna goederen wegmaakt of als vereffenaar geen rekening aflegt. -/
@[artikel "1:103" 4, artikel "1:103" 5, artikel "1:107" 2, artikel "1:108" 2]
def art1_103_nogAansprakelijk (wasAlAansprakelijk naderhandWeggemaakt vereffenaarInGebreke : Bool) : Bool :=
  wasAlAansprakelijk || naderhandWeggemaakt || vereffenaarInGebreke

/-- Art. 1:103 lid 5 en 6: het verhaal tussen de echtgenoten na afstand. `beiden`: vóór de ontbinding waren zij allebei voor het geheel aansprakelijk; dan is alles boven de helft verhaalbaar. Anders heeft de ander voor alles verhaal
op wie afstand deed en de schuld maakte. -/
@[artikel "1:103" 5, artikel "1:103" 6]
def art1_103_verhaal (betaald schuld : Nat) (beiden : Bool) : Nat := if beiden then betaald - schuld / 2 else betaald

/-- Art. 1:108 lid 1: doen beiden afstand, dan wast niets aan en moeten zij de gemeenschap vereffenen, zoveel mogelijk volgens Boek 4 (titel 6, afdeling 3). -/
@[artikel "1:108" 1]
def art1_108_vereffenen (eenAfstand anderAfstand : Bool) : Bool := eenAfstand && anderAfstand

/-! ## Opheffing (art. 1:109–1:113) -/

/-- Art. 1:109: waarom een echtgenoot opheffing van de gemeenschap kan vragen. -/
@[artikel "1:109"]
inductive Opheffingsgrond where
  | lichtvaardigSchulden
  | verspilling
  | tegenBestuurVanAnder
  | weigertInlichtingen
  deriving DecidableEq, Repr

/-- Art. 1:109 en 1:110: het verzoek kan bij elk van de gronden, met bewarende maatregelen uit het Wetboek van Burgerlijke Rechtsvordering. -/
@[artikel "1:109", artikel "1:110"]
def art1_109_kan (gronden : List Opheffingsgrond) : Bool := !gronden.isEmpty

vereist WetboekVanBurgerlijkeRechtsvordering voor art1_109_kan omdat "art. 1:110: bewarende maatregelen"

/-- Benadeling van de gemeenschap (art. 1:111 bij opheffing, 1:164 bij echtscheiding, 1:174 bij scheiding van tafel en bed en 1:139 lid 2 bij verrekening): lichtvaardige schulden, verspilling of een handeling zonder de toestemming van
art. 1:88. Alleen vanaf zes maanden vóór het geding. -/
@[artikel "1:111" 1, artikel "1:164" 1, artikel "1:174" 1, artikel "1:139" 2]
def benadeling (gedingAanvang gedaan : Dag) (lichtvaardigOfVerspild zonderToestemming88 : Bool) : Bool :=
  (lichtvaardigOfVerspild || zonderToestemming88) && decide (gedingAanvang ≤ Kalender.maandenLater gedaan 6)

/-- Art. 1:111 lid 2, 1:164 lid 2 en 1:174 lid 2: vorderen kan tot drie jaar, bij opheffing na het verzoek, bij de andere na de inschrijving van de beschikking. -/
@[artikel "1:111" 2, artikel "1:164" 2, artikel "1:174" 2]
def benadelingUiterlijk (verzoekOpheffing : Option Dag) (inschrijving : Dag) : Dag := Kalender.jarenLater (verzoekOpheffing.getD inschrijving) 3

/-- Art. 1:113: na opheffing kan er alleen met huwelijkse voorwaarden weer een gemeenschap komen. -/
@[artikel "1:113"]
def art1_113_opnieuw (bijHuwelijkseVoorwaarden : Bool) : Bool := bijHuwelijkseVoorwaarden

/-- Art. 1:93: van deze titel mag worden afgeweken bij huwelijkse voorwaarden, tenzij de bepaling dat zelf verbiedt, zoals art. 1:94 lid 4 en 1:103 lid 1. -/
@[artikel "1:93"]
def art1_93_afwijken (bijHuwelijkseVoorwaarden bepalingVerzetZich : Bool) : Bool := bijHuwelijkseVoorwaarden && !bepalingVerzetZich

end Wetgeving.BurgerlijkWetboek
