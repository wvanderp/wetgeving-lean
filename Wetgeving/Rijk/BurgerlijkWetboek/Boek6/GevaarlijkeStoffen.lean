import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AansprakelijkheidVoorZaken
import Wetgeving.Rijk.Omgevingswet.H05.BevoegdGezag
import Wetgeving.Rijk.WetOpenOverheid.H05.Openbaarheid

/-!
# Burgerlijk Wetboek Boek 6: gevaarlijke stoffen, stortplaatsen en mijnbouw (art. 6:175–6:178)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

De verjaring van deze vorderingen staat bij art. 3:310 (`Vordering.milieuschade` en `Schadegebeurtenis`). De regels van Boek 8 over gevaarlijke stoffen aan boord van zeeschepen, binnenschepen, voertuigen en spoorvoertuigen zijn nog niet uitgewerkt; dat zij gelden, is hier invoer.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Gevaarlijke stoffen (art. 6:175) -/

/-- Waarom een stof bijzonder gevaarlijk is (art. 6:175 lid 1 en 6). -/
@[artikel "6:175" 1, artikel "6:175" 6]
inductive Stofgevaar where
  /-- Bekend is dat zij een bijzonder gevaar van ernstige aard oplevert (oordeel). `ingedeeld`: zij is ook ingedeeld volgens Verordening (EG) nr. 1272/2008, in welke klasse ook. -/
  | bekend (ingedeeld : Bool)
  /-- Ingedeeld volgens Verordening (EG) nr. 1272/2008 als ontplofbaar, oxiderend, ontvlambaar of vergiftig. -/
  | ingedeeld
  /-- Volgens die verordening ingedeeld, maar niet als een van deze vier, zoals een bijtende stof. Is ook zonder aanwijzing bekend dat zij een bijzonder gevaar oplevert, dan geldt `bekend true`. -/
  | andersIngedeeld
  /-- Lid 6: aangewezen bij algemene maatregel van bestuur. `binnenBeperking`: de aanwijzing is beperkt tot concentraties, gevaren of situaties, en dit geval valt daarbinnen. Is ook zonder de aanwijzing bekend dat zij een bijzonder gevaar oplevert, of is zij als een van de vier ingedeeld, dan geldt `bekend` of `ingedeeld`. -/
  | aangewezen (binnenBeperking : Bool)
  | geen
  deriving DecidableEq, Repr

/-- Art. 6:175 lid 1 en 6: levert de stof een bijzonder gevaar van ernstige aard op, of wordt zij geacht dat te doen? -/
@[artikel "6:175" 1, artikel "6:175" 6]
def Stofgevaar.bijzonder : Stofgevaar → Bool
  | .bekend _ | .ingedeeld => true
  | .aangewezen b => b
  | .andersIngedeeld | .geen => false

/-- Art. 6:175 lid 6, tweede zin: kan de regering de stof aanwijzen? "In elk geval" als zij volgens de verordening is ingedeeld, in welke klasse ook en ook als haar gevaar al bekend is. Wat al is aangewezen, kan opnieuw worden aangewezen, bijvoorbeeld met een ruimere beperking. Voor andere stoffen stelt de tekst geen grens; daar telt het oordeel van de regering (`regeringVindtNodig`), ook als nog niet bekend is dat
de stof bijzonder gevaarlijk is. Andere lezing: buiten de ingedeelde stoffen kan alleen een stof worden aangewezen die al aan de omschrijving van lid 1 voldoet; dan voegt "wordt geacht" weinig toe. -/
@[artikel "6:175" 6]
def Stofgevaar.aanwijsbaar (g : Stofgevaar) (regeringVindtNodig : Bool) : Bool := match g with
  | .ingedeeld | .andersIngedeeld | .aangewezen _ => true
  | .bekend ookIngedeeld => ookIngedeeld || regeringVindtNodig
  | .geen => regeringVindtNodig

/-- **Een bijtende stof valt niet vanzelf onder de zware regel, maar kan er met een besluit onder worden gebracht.** Voor een ontvlambare stof is dat besluit niet nodig. Ook een nieuwe stof die nergens is ingedeeld, kan worden aangewezen, als de regering dat nodig vindt. -/
theorem art6_175_lid6_aanwijzing (b n : Bool) : Stofgevaar.andersIngedeeld.bijzonder = false ∧ Stofgevaar.andersIngedeeld.aanwijsbaar n = true ∧ (Stofgevaar.aangewezen b).bijzonder = b ∧ Stofgevaar.ingedeeld.bijzonder = true ∧ Stofgevaar.ingedeeld.aanwijsbaar n = true ∧
    Stofgevaar.geen.bijzonder = false ∧ Stofgevaar.geen.aanwijsbaar n = n := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Een ingedeelde stof kan "in elk geval" worden aangewezen, ook als haar gevaar al bekend is.** Bij een stof die niet is ingedeeld, beslist het oordeel van de regering, hoe bekend het gevaar ook is. Een eerdere aanwijzing staat een nieuwe niet in de weg. -/
theorem art6_175_lid6_inElkGeval (b n : Bool) : (Stofgevaar.bekend true).aanwijsbaar n = true ∧ (Stofgevaar.bekend false).aanwijsbaar n = n ∧ (Stofgevaar.bekend b).bijzonder = true ∧ (Stofgevaar.aangewezen b).aanwijsbaar n = true := ⟨rfl, rfl, rfl, rfl⟩

/-- Wie de stof heeft (art. 6:175 lid 1–3). -/
@[artikel "6:175" 1, artikel "6:175" 2, artikel "6:175" 3]
inductive Stofhouder where
  /-- Lid 1: wie de stof in beroep of bedrijf gebruikt of onder zich heeft, of een rechtspersoon die dat in de uitoefening van zijn taak doet. -/
  | gebruiker (beroepBedrijfOfTaakRechtspersoon : Bool)
  /-- Lid 2: een bewaarder die van het bewaren van zulke stoffen zijn bedrijf maakt. `inMacht`: de stof bevindt zich nu in zijn macht. -/
  | bewaarbedrijf (inMacht : Bool)
  /-- Lid 2: een vervoerder, expediteur, stuwadoor, bewaarder of soortgelijke ondernemer die de stof "ten vervoer of uit hoofde van een met het vervoer samenhangende overeenkomst" ontving. `boek8Geldt`: Boek 8 zet dit artikel voor deze stof opzij, wie van de ondernemers haar ook in zijn macht heeft (zie `StofAanBoord.boek8Geldt`); `inMacht`: hij is alleen aansprakelijk "voor de periode waarin de stof zich in zijn macht
  bevindt". -/
  | vervoerder (boek8Geldt inMacht : Bool)
  /-- Lid 3: de stof zit in een leiding. `voorDitGebouw`: de leiding zit in een gebouw of werk en strekt tot toevoer of afvoer daarvoor. De uitzondering geldt "voor zover": dient de leiding ook een ander pand, dan telt voor welke van de twee functies de schade ontstond. -/
  | leidingbeheerder (voorDitGebouw : Bool)
  deriving DecidableEq, Repr

/-- Waar de stof is, voor de vraag of Boek 8 art. 6:175 opzijzet (art. 8:621, 8:1031, 8:1211 en 8:1671, lid 1–4). -/
@[artikel "6:175" 2]
structure StofAanBoord where
  /-- Lid 2: zij is aan boord van een schip, voertuig of spoorvoertuig, van het begin van het inladen tot het einde van het lossen. -/
  aanBoord : Bool
  /-- Zij is een "gevaarlijke stof" als bedoeld in Boek 8: daarvoor aangewezen bij algemene maatregel van bestuur, en dit geval valt binnen de beperkingen van dat besluit (art. 8:620, 8:1030, 8:1210 en 8:1670, onder a). -/
  aangewezenVoorBoek8 : Bool
  /-- Lid 3: het schip of voertuig wordt alleen gebruikt op een terrein dat niet voor publiek toegankelijk is, als onderdeel van het bedrijf daar. -/
  alleenOpBedrijfsterrein : Bool := false
  /-- Lid 1: de reder, eigenaar, exploitant of spoorwegonderneming is tegenover de eiser aansprakelijk uit een exploitatieovereenkomst, of kan zich tegenover hem daarop beroepen. -/
  exploitatieovereenkomstMetEiser : Bool := false
  deriving DecidableEq, Repr

/-- Zet Boek 8 art. 6:175 opzij? Lid 4 van de vier artikelen: op stoffen aan boord "is dat artikel niet van toepassing, tenzij zich het geval van het derde lid voordoet".
Leeskeuze: "overeenkomstig het tweede lid" aan boord is alleen een "gevaarlijke stof", want over die gaat lid 2. Voor een stof die niet voor Boek 8 is aangewezen, geldt de afdeling niet, en blijft art. 6:175 gelden ("zonder dat afdeling ... van toepassing is"). Andere lezing: lid 4 neemt uit lid 2
alleen de periode over en zet art. 6:175 opzij voor elke stof als daar bedoeld; dan is voor een niet aangewezen stof niemand zonder schuld aansprakelijk.
Leeskeuze: bij een exploitatieovereenkomst met de eiser (lid 1) blijft art. 6:175 ook opzij, want lid 4 noemt alleen lid 3 als uitzondering; de eiser is dan op die overeenkomst aangewezen. Andere lezing: lid 1 verklaart de hele afdeling niet van toepassing, dus ook lid 4, en art. 6:175 lid 2
vraagt juist of die afdeling van toepassing is; dan geldt art. 6:175 weer. Voor verontreiniging door bunkerolie (art. 8:621 lid 5) geldt hetzelfde: ook dat lid noemt lid 4 niet als uitzondering. -/
@[artikel "6:175" 2]
def StofAanBoord.boek8Geldt (s : StofAanBoord) : Bool := s.aanBoord && s.aangewezenVoorBoek8 && !s.alleenOpBedrijfsterrein

/-- De regelingen van Boek 8 waarnaar art. 6:175 lid 2, 6:176 lid 5 en 6:197 lid 1 en 2 verwijzen: titel en afdeling, zoals het er staat. -/
@[artikel "6:175" 2, artikel "6:176" 5]
def boek8VolgensDeTekst : List (Nat × Nat) := [(6, 4), (11, 4), (14, 1), (19, 4)]

/-- In welke titels en afdelingen Boek 8 gevaarlijke stoffen aan boord werkelijk regelt: zeeschip (8:620 en verder), binnenschip (8:1030), voertuig (8:1210) en spoorvoertuig (8:1670). Titel 19 heeft maar twee afdelingen (BWBR0005034). -/
@[artikel "6:175" 2, artikel "6:176" 5]
def boek8GevaarlijkeStoffenAanBoord : List (Nat × Nat) := [(6, 4), (11, 4), (14, 1), (19, 2)]

/-- **De verwijzing naar afdeling 4 van titel 19 van Boek 8 klopt niet**: gevaarlijke stoffen aan boord van een spoorvoertuig staan in afdeling 2. De drie andere verwijzingen kloppen. -/
theorem art6_175_lid2_verkeerdeAfdeling : boek8VolgensDeTekst.filter (!boek8GevaarlijkeStoffenAanBoord.contains ·) = [(19, 4)] ∧ boek8GevaarlijkeStoffenAanBoord.filter (!boek8VolgensDeTekst.contains ·) = [(19, 2)] := by decide

/-- De stof is aan boord en Boek 8 geldt daarvoor. Dan is art. 6:175 op die stof voor niemand van toepassing (art. 8:621, 8:1031, 8:1211 en 8:1671, telkens lid 4). -/
@[artikel "6:175" 2]
def Stofhouder.onderBoek8 : Stofhouder → Bool
  | .vervoerder boek8 _ => boek8
  | _ => false

/-- Art. 6:175 lid 2 en 3: neemt deze houder de aansprakelijkheid over van wie de stof gebruikt of onder zich heeft? "Dan rust de aansprakelijkheid uit het eerste lid op deze": in plaats van op de ander. -/
@[artikel "6:175" 2, artikel "6:175" 3]
def Stofhouder.treedtInPlaats : Stofhouder → Bool
  | .gebruiker _ => false
  | .bewaarbedrijf macht | .vervoerder _ macht => macht
  | .leidingbeheerder gebouw => !gebouw

/-- Art. 6:175 lid 1–3: rust de aansprakelijkheid op deze houder als het gevaar zich verwezenlijkt? `anderen`: wie verder met de stof te maken heeft. Geldt voor een van hen Boek 8, dan is niemand volgens dit artikel aansprakelijk. Zit er een bewaarder, vervoerder of leidingbeheerder bij die
in de plaats treedt, dan is de gebruiker vrij. Tussen een bewaarder en een leidingbeheerder kiest de tekst niet; dan zijn beiden aansprakelijk. -/
@[artikel "6:175" 1, artikel "6:175" 2, artikel "6:175" 3]
def Stofhouder.aansprakelijk (h : Stofhouder) (g : Stofgevaar) (verwezenlijkt : Bool) (anderen : List Stofhouder := []) : Bool := g.bijzonder && verwezenlijkt && !(h :: anderen).any (·.onderBoek8) && match h with
  | .gebruiker b => b && !anderen.any (·.treedtInPlaats)
  | .bewaarbedrijf macht | .vervoerder _ macht => macht
  | .leidingbeheerder gebouw => !gebouw

/-- **Een vat benzine bij een garage en bij een hobbyist.** Alleen wie de stof beroepsmatig heeft, is zonder schuld aansprakelijk, en pas als het gevaar zich verwezenlijkt. Een opslagbedrijf en een vervoerder zijn dat ook, maar tijdens het vervoer over de weg geldt Boek 8 in plaats van dit
artikel. Een aanwijzing helpt niet voor een geval dat buiten de beperking van het besluit valt; dan geldt het artikel alleen als het gevaar bekend is of de stof als ontplofbaar, oxiderend, ontvlambaar of vergiftig is ingedeeld. -/
theorem art6_175_wie : (Stofhouder.gebruiker true).aansprakelijk .ingedeeld true = true ∧ (Stofhouder.gebruiker false).aansprakelijk .ingedeeld true = false ∧ (Stofhouder.vervoerder true true).aansprakelijk .ingedeeld true = false ∧
    (Stofhouder.vervoerder false true).aansprakelijk .ingedeeld true = true ∧ (Stofhouder.bewaarbedrijf true).aansprakelijk .ingedeeld true = true ∧ (Stofhouder.bewaarbedrijf true).aansprakelijk (.aangewezen false) true = false ∧
    (Stofhouder.gebruiker true).aansprakelijk (.bekend true) false = false := by decide

/-- **Zolang het gif bij de opslag of de vervoerder is, of in de buis van een leidingbeheerder, is de fabriek er niet zonder schuld voor aansprakelijk.** Heeft de opslag of de vervoerder de stof niet meer in zijn macht, dan is die vrij en de fabriek weer aansprakelijk. De leiding in
de fabriek zelf ontlast haar niet. -/
theorem art6_175_inPlaatsVanDeGebruiker (g : Stofgevaar) (m : Bool) : (Stofhouder.gebruiker true).aansprakelijk g true [.bewaarbedrijf m] = (g.bijzonder && !m) ∧ (Stofhouder.gebruiker true).aansprakelijk g true [.vervoerder false m] = (g.bijzonder && !m) ∧
    (Stofhouder.gebruiker true).aansprakelijk g true [.leidingbeheerder m] = (g.bijzonder && m) ∧ (Stofhouder.bewaarbedrijf m).aansprakelijk g true [.gebruiker true] = (g.bijzonder && m) ∧ (Stofhouder.vervoerder false m).aansprakelijk g true [.gebruiker true] = (g.bijzonder && m) ∧
    (Stofhouder.gebruiker true).aansprakelijk g true [.gebruiker true] = g.bijzonder := by
  cases m <;> simp [Stofhouder.aansprakelijk, Stofhouder.treedtInPlaats, Stofhouder.onderBoek8]

/-- **Is het gif aan boord en geldt Boek 8, dan is niemand volgens art. 6:175 aansprakelijk**: de fabriek niet, en ook de expediteur niet die het al heeft afgegeven. -/
theorem art6_175_aanBoord (h : Stofhouder) (g : Stofgevaar) (v m : Bool) (l : List Stofhouder) : h.aansprakelijk g v (.vervoerder true m :: l) = false ∧ (Stofhouder.vervoerder true m).aansprakelijk g v l = false := by
  simp [Stofhouder.aansprakelijk, Stofhouder.onderBoek8]

/-- **Wie een contract met de vervoerder heeft, kan ook niet terugvallen op art. 6:175 zolang de stof aan boord is.** Rijdt de tankwagen alleen op het eigen fabrieksterrein, is de stof niet voor Boek 8 aangewezen, of is zij gelost, dan geldt art. 6:175 wel. -/
theorem art6_175_exploitatieovereenkomst (g : Stofgevaar) (o m b : Bool) (h : Stofhouder) : h.aansprakelijk g true [.vervoerder ({ aanBoord := true, aangewezenVoorBoek8 := true, exploitatieovereenkomstMetEiser := o } : StofAanBoord).boek8Geldt m] = false ∧
    (Stofhouder.vervoerder ({ aanBoord := true, aangewezenVoorBoek8 := true, alleenOpBedrijfsterrein := true, exploitatieovereenkomstMetEiser := o } : StofAanBoord).boek8Geldt true).aansprakelijk g true = g.bijzonder ∧
    (Stofhouder.vervoerder ({ aanBoord := true, aangewezenVoorBoek8 := false, alleenOpBedrijfsterrein := b, exploitatieovereenkomstMetEiser := o } : StofAanBoord).boek8Geldt true).aansprakelijk g true = g.bijzonder ∧
    (Stofhouder.gebruiker true).aansprakelijk g true [.vervoerder ({ aanBoord := false, aangewezenVoorBoek8 := true, exploitatieovereenkomstMetEiser := o } : StofAanBoord).boek8Geldt false] = g.bijzonder := by
  simp [Stofhouder.aansprakelijk, Stofhouder.onderBoek8, Stofhouder.treedtInPlaats, StofAanBoord.boek8Geldt]

/-- Art. 6:175 lid 4: bij verontreiniging van lucht, water of bodem telt wie de stof had toen de gebeurtenis begon die ertoe leidde. Kwam zij verpakt in de grond of het water, dan geldt die gebeurtenis als begonnen toen dat gebeurde, niet toen het vat ging
lekken. -/
@[artikel "6:175" 4]
def art6_175_lid4_beginGebeurtenis (lek : Dag) (verpaktAchtergelaten : Option Dag) : Dag := verpaktAchtergelaten.elim lek (min lek)

/-- **Wie vaten begraaft, blijft aansprakelijk, ook als zij pas onder een volgende eigenaar gaan lekken.** -/
theorem art6_175_lid4_vaten (oud nieuw : String) (b o l : Dag) (h1 : b < o) (h2 : o ≤ l) : let p : List Gebruiksperiode := [⟨[oud], b⟩, ⟨[nieuw], o⟩]
    gebruikerOp p (art6_175_lid4_beginGebeurtenis l (some b)) = [oud] ∧ gebruikerOp p (art6_175_lid4_beginGebeurtenis l none) = [nieuw] := by
  have hb : b ≤ l := Nat.le_trans (Nat.le_of_lt h1) h2
  constructor
  · have h3 : min l b = b := Nat.min_eq_right hb
    simp [gebruikerOp, art6_175_lid4_beginGebeurtenis, h3, Nat.not_le.2 h1]
  · simp [gebruikerOp, art6_175_lid4_beginGebeurtenis, hb, h2]

/-- Art. 6:175 lid 5: hoort de aansprakelijkheid voor een roerende zaak of een opstal (art. 6:173 en 6:174) bij wie voor de stof aansprakelijk is? Als de stof die zaak vormt, erin is verpakt of in een daarvoor bestemd gebouw of werk is opgeslagen, en de
schade door het gevaar van de stof kwam. -/
@[artikel "6:175" 5]
def art6_175_lid5_wie {α : Type} (drager stofhouder : α) (stofInOfVanDeZaak schadeDoorStofgevaar : Bool) : α := if stofInOfVanDeZaak && schadeDoorStofgevaar then stofhouder else drager

/-- Art. 6:181 lid 3: stelt een bedrijf de stof ter beschikking voor gebruik in het beroep of bedrijf van een ander, dan is die ander aansprakelijk. -/
@[artikel "6:181" 3]
def art6_181_lid3_wie {α : Type} (verstrekker gebruiker : α) (inBedrijfVanAnder : Bool) : α := if inBedrijfVanAnder then gebruiker else verstrekker

/-- **Eén adres voor de schade.** Lekt gif uit een verroeste tank, dan betaalt wie het gif heeft, niet de eigenaar van de tank; valt de tank om en breekt zij een muur, dan wel de eigenaar. Verhuurt een bedrijf gasflessen aan een lasser, dan is de lasser aan
zet. -/
theorem art6_175_lid5_tank : art6_175_lid5_wie "tankeigenaar" "chemiebedrijf" true true = "chemiebedrijf" ∧ art6_175_lid5_wie "tankeigenaar" "chemiebedrijf" true false = "tankeigenaar" ∧
    art6_181_lid3_wie "verhuurder" "lasser" true = "lasser" ∧ art6_181_lid3_wie "winkel" "klant" false = "winkel" := by decide

/-! ## Stortplaatsen (art. 6:176) -/

/-- Een terrein dat de exploitant bestemde om stoffen, geheel of ten dele van anderen, op of in de bodem te brengen om zich ervan te ontdoen (art. 6:176 lid 6). -/
@[artikel "6:176" 6]
def art6_176_lid6_stortplaats (bestemdVoorStorten deelsVanAnderen omZichTeOntdoen opOfInBodem : Bool) : Bool := bestemdVoorStorten && deelsVanAnderen && omZichTeOntdoen && opOfInBodem

/-- Wie een stortplaats exploiteert (art. 6:176 lid 2). -/
@[artikel "6:176" 2]
inductive Stortexploitant where
  /-- Onder a: voor hem geldt de omgevingsvergunning. -/
  | vergunninghouder
  /-- Onder b: hij exploiteert zonder dat voor hem een vergunning geldt. -/
  | zonderVergunning
  /-- Hij heeft geen vergunning en exploiteert ook niet, zoals wie alleen afval brengt. -/
  | nietExploitant
  deriving DecidableEq, Repr

/-- Art. 6:176 lid 2. -/
@[artikel "6:176" 2]
def Stortexploitant.geldt : Stortexploitant → Bool
  | .nietExploitant => false
  | _ => true

/-- Art. 6:176 lid 2 met art. 5.1 lid 2 onder b van de Omgevingswet: welke positie iemand heeft. `aangewezen`: deze milieubelastende activiteit is als vergunningplichtig aangewezen; `heeftVergunning`: voor hem geldt een omgevingsvergunning om de stortplaats op te
richten, te veranderen of in werking te hebben. -/
@[artikel "6:176" 2]
def stortpositie (aangewezen heeftVergunning exploiteert : Bool) : Stortexploitant :=
  if Omgevingswet.art5_1_vergunningplicht .milieubelastend aangewezen && heeftVergunning then .vergunninghouder else if exploiteert then .zonderVergunning else .nietExploitant

/-- **Zonder vergunning storten maakt de exploitant niet minder aansprakelijk, en wie de vergunning heeft is het ook als een ander het werk doet.** -/
theorem art6_176_lid2_vergunning (a v : Bool) : (stortpositie a v true).geldt = true ∧ (stortpositie true true false).geldt = true ∧ (stortpositie a false false).geldt = false := by cases a <;> cases v <;> decide

/-- Schade door verontreiniging vanaf een stortplaats (art. 6:176 lid 1, 3 en 4). -/
@[artikel "6:176" 1, artikel "6:176" 3, artikel "6:176" 4]
structure Stortschade where
  exploitanten : List Gebruiksperiode
  bekendOp : Dag
  /-- De verontreiniging komt van stoffen die voor de sluiting zijn gestort. -/
  gestortVoorSluiting : Bool := true
  /-- De dag van sluiting volgens de geldende overheidsvoorschriften; `none`: nog open, of niet volgens de voorschriften gesloten. -/
  volgensRegelsGesloten : Option Dag := none
  /-- De schade is het gevolg van gebruik in strijd met wat voor de gesloten stortplaats is voorgeschreven. -/
  verbodenGebruikNaSluiting : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:176 lid 1, 3 en 4: welke exploitanten betalen? Waren er tegelijk meer, dan allemaal, hoofdelijk (art. 6:182). `[]`: niemand op grond van dit artikel. Meer dan twintig jaar na een sluiting volgens de regels houdt het op. -/
@[artikel "6:176" 1, artikel "6:176" 3, artikel "6:176" 4]
def Stortschade.aansprakelijke (s : Stortschade) : List String :=
  if !s.gestortVoorSluiting || s.volgensRegelsGesloten.any (jarenLater · 20 < s.bekendOp) || s.verbodenGebruikNaSluiting then [] else gebruikerOp s.exploitanten s.bekendOp

/-- **Twintig jaar na een nette sluiting is de exploitant vrij, na een slordige sluiting nooit.** Voor stoffen van na de sluiting en voor verboden gebruik van de grond staat hij niet in. -/
theorem art6_176_lid4_twintig : let s : Stortschade := { exploitanten := [⟨["stort"], 0⟩], bekendOp := Datum.nr ⟨2026, 5, 1⟩, volgensRegelsGesloten := some (Datum.nr ⟨2006, 5, 1⟩) }
    s.aansprakelijke = ["stort"] ∧ ({ s with bekendOp := Datum.nr ⟨2026, 5, 2⟩ } : Stortschade).aansprakelijke = [] ∧ ({ s with bekendOp := Datum.nr ⟨2126, 5, 1⟩, volgensRegelsGesloten := none } : Stortschade).aansprakelijke = ["stort"] ∧
    ({ s with verbodenGebruikNaSluiting := true } : Stortschade).aansprakelijke = [] ∧ ({ s with gestortVoorSluiting := false } : Stortschade).aansprakelijke = [] := by decide +kernel

/-- Wat iemand met de stoffen deed die op de stortplaats liggen (art. 6:176 lid 5 en 6). -/
@[artikel "6:176" 5, artikel "6:176" 6]
inductive Stortwijze where
  /-- Zelf op of in de bodem gebracht. -/
  | inBodemGebracht
  /-- Lid 6: "elke vorm van deponeren of afgeven van de stof op de stortplaats". -/
  | gedeponeerd | afgegeven
  /-- Lid 5: hij heeft ze "doen storten" door een ander. -/
  | latenStorten
  /-- Hij had de stof, maar stortte haar niet en liet haar ook niet storten, zoals wie haar eerder verkocht. -/
  | nietGestort
  deriving DecidableEq, Repr

/-- Art. 6:176 lid 5 en 6: hoort hij bij "degenen die de stoffen daar hebben gestort of doen storten"? Afgeven bij de poort is ook storten. -/
@[artikel "6:176" 5, artikel "6:176" 6]
def Stortwijze.gestortOfDoenStorten : Stortwijze → Bool
  | .nietGestort => false
  | _ => true

/-- Art. 6:176 lid 5, tweede zin: op wie rust de aansprakelijkheid uit art. 6:173 voor een zaak die op de stortplaats is gestort? Op wie als exploitant aansprakelijk is, in plaats van op de bezitter, ook als de stort niet wettelijk is toegelaten: die eis staat alleen in de eerste zin.
`bezitters`: op wie zij volgens art. 6:173 en 6:180 rust. Leeskeuzes: is er geen exploitant aansprakelijk, bijvoorbeeld twintig jaar na de sluiting, dan verschuift er niets. En de zin geldt hier alleen voor schade door verontreiniging, want alleen daarvoor is iemand "krachtens de voorgaande
leden als exploitant" aansprakelijk. Andere lezing: ook voor ander gevaar, zoals een ontploffing. -/
@[artikel "6:176" 5]
def Stortschade.voorGestorteZaak (s : Stortschade) (bezitters : List String) : List String := if s.aansprakelijke.isEmpty then bezitters else s.aansprakelijke

/-- Art. 6:176 lid 5: op wie rust de aansprakelijkheid uit art. 6:175 voor een gestorte stof? Tweede zin: op de aansprakelijke exploitant, net als bij een zaak. Is die er niet, dan op `houders`: op wie zij volgens art. 6:175 rust, elk met wat die met de stof deed. Eerste zin: wie van hen de stof
stortte of liet storten, is vrij als de stort wettelijk was toegelaten; de anderen niet. Net als `Stortschade.voorGestorteZaak` alleen voor schade door verontreiniging.
Leeskeuze: "rust op" betekent ook bij een stort die niet is toegelaten: in plaats van op de storter, zoals in art. 6:175 lid 2 en 3. De tweede zin stelt geen voorwaarde over een toegelaten stort. Tegenargument: "wettelijk is toegelaten" in de eerste zin
doet dan voor art. 6:175 alleen nog iets als er geen aansprakelijke exploitant is; verder telt die eis alleen voor Boek 8. Andere lezing daarom: bij een stort die niet is toegelaten, is de storter naast de exploitant aansprakelijk, omdat de eerste zin hem niet bevrijdt. -/
@[artikel "6:176" 5]
def Stortschade.voorGestorteStof (s : Stortschade) (houders : List (String × Stortwijze)) (stortWettelijkToegelaten : Bool) : List String :=
  s.voorGestorteZaak ((houders.filter fun h => !(stortWettelijkToegelaten && h.2.gestortOfDoenStorten)).map (·.1))

/-- Art. 6:176 lid 5: kan deze houder voor de gestorte stof nog worden aangesproken op grond van art. 6:175 of van de regelingen van Boek 8 over gevaarlijke stoffen? Voor art. 6:175 niet als er een aansprakelijke exploitant is (zie `Stortschade.voorGestorteStof`), voor geen van beide als hij stortte
of liet storten op een wettelijk toegelaten stort. `volgensBoek8`: een van die regelingen maakt hem aansprakelijk; zij zijn nog niet uitgewerkt. `anderen`: zie `Stofhouder.aansprakelijk`. -/
@[artikel "6:176" 5]
def art6_176_lid5_storterAansprakelijk (s : Stortschade) (houder : Stofhouder) (g : Stofgevaar) (verwezenlijkt volgensBoek8 : Bool) (wijze : Stortwijze) (stortWettelijkToegelaten : Bool) (anderen : List Stofhouder := []) : Bool :=
  ((houder.aansprakelijk g verwezenlijkt anderen && s.aansprakelijke.isEmpty) || volgensBoek8) && !(stortWettelijkToegelaten && wijze.gestortOfDoenStorten)

/-- **Wie zijn afval naar een legale stort brengt of laat brengen, is ervan af**, ook als de exploitant na twintig jaar vrij is. Zolang hij de stort niet zelf exploiteert en er geen vergunning voor heeft, is hij ook geen exploitant. -/
theorem art6_176_lid5_legaal (s : Stortschade) (g : Stofgevaar) (h : Stofhouder) (v b a : Bool) (l : List Stofhouder) : ([Stortwijze.inBodemGebracht, .gedeponeerd, .afgegeven, .latenStorten].all fun w => !art6_176_lid5_storterAansprakelijk s h g v b w true l) = true ∧
    (stortpositie a false false).geldt = false := by
  simp [art6_176_lid5_storterAansprakelijk, Stortwijze.gestortOfDoenStorten, stortpositie, Stortexploitant.geldt]

/-- **Wie alleen zijn eigen afval op zijn terrein begraaft, heeft geen stortplaats**: de stoffen moeten "geheel of ten dele van anderen" komen (art. 6:176 lid 6). Ontbreekt een van de drie andere eisen, dan is het er ook geen. -/
theorem art6_176_lid6_eigenAfval (b a o p : Bool) : art6_176_lid6_stortplaats b false o p = false ∧ art6_176_lid6_stortplaats false a o p = false ∧ art6_176_lid6_stortplaats b a false p = false ∧
    art6_176_lid6_stortplaats b a o false = false ∧ art6_176_lid6_stortplaats true true true true = true := by simp [art6_176_lid6_stortplaats]

/-- **Bij een illegale stort betaalt de exploitant, en pas als er geen aansprakelijke exploitant is, de fabriek die er haar gif afgaf** (art. 6:175). Was de stof toen nog in de macht van de vervoerder, dan is de fabriek ook dan vrij. Wie de stof niet stortte, zoals een vorige gebruiker, kan zich ook bij een
legale stort niet op de eerste zin beroepen. -/
theorem art6_176_lid5_illegaal (s : Stortschade) (w : Stortwijze) (t : Bool) : let fabriek (w : Stortwijze) (t : Bool) := art6_176_lid5_storterAansprakelijk s (.gebruiker true) .ingedeeld true false w t
    fabriek w false = s.aansprakelijke.isEmpty ∧ fabriek .nietGestort t = s.aansprakelijke.isEmpty ∧ art6_176_lid5_storterAansprakelijk s (.gebruiker true) .ingedeeld true false w t [.vervoerder false true] = false := by
  simp [art6_176_lid5_storterAansprakelijk, Stortwijze.gestortOfDoenStorten, Stofhouder.aansprakelijk, Stofhouder.treedtInPlaats, Stofhouder.onderBoek8, Stofgevaar.bijzonder]

/-- **De twee regels over de storter zeggen altijd hetzelfde over art. 6:175**, bij een legale en bij een illegale stort: hij staat op de lijst van aansprakelijken precies als hij kan worden aangesproken. Exploiteert hij de stort zelf mee, dan staat hij er al als exploitant op. -/
theorem art6_176_lid5_eensluidend (s : Stortschade) (storter : String) (h : Stofhouder) (g : Stofgevaar) (v t : Bool) (w : Stortwijze) (l : List Stofhouder) (hs : s.aansprakelijke.contains storter = false) :
    (s.voorGestorteStof (if h.aansprakelijk g v l then [(storter, w)] else []) t).contains storter = art6_176_lid5_storterAansprakelijk s h g v false w t l := by
  simp only [Stortschade.voorGestorteStof, Stortschade.voorGestorteZaak, art6_176_lid5_storterAansprakelijk]
  cases hl : s.aansprakelijke.isEmpty <;> cases h.aansprakelijk g v l <;> cases t <;> cases hw : w.gestortOfDoenStorten <;> simp_all

/-- **Een vervoerder die gif naar een illegale stort brengt, blijft volgens Boek 8 aansprakelijk**, ook naast de exploitant, al geldt art. 6:175 voor hem niet. Op een legale stort is hij ook daarvan vrij. -/
theorem art6_176_lid5_vervoerder (s : Stortschade) (g : Stofgevaar) (b v m t : Bool) : (Stofhouder.vervoerder true m).aansprakelijk g v = false ∧ art6_176_lid5_storterAansprakelijk s (.vervoerder true m) g v b .afgegeven t = (b && !t) := by
  simp [art6_176_lid5_storterAansprakelijk, Stofhouder.aansprakelijk, Stofhouder.onderBoek8, Stortwijze.gestortOfDoenStorten]

/-- **Lekt een gestorte tank en vervuilt dat de bodem, dan betaalt de stort en niet de eigenaar van de tank of de fabriek van het gif.** Is de exploitant twintig jaar na een nette sluiting vrij, dan valt men voor de tank (art. 6:173) terug op de eigenaar. Voor het gif (art. 6:175) betaalt dan
niemand als de stort wettelijk was toegelaten, en anders de fabriek. -/
theorem art6_176_lid5_lekkeTank : let s : Stortschade := { exploitanten := [⟨["stort"], 0⟩], bekendOp := Datum.nr ⟨2026, 5, 1⟩, volgensRegelsGesloten := some (Datum.nr ⟨2006, 5, 1⟩) }
    let later : Stortschade := { s with bekendOp := Datum.nr ⟨2026, 5, 2⟩ }
    s.voorGestorteZaak ["eigenaar"] = ["stort"] ∧ s.voorGestorteStof [("fabriek", .afgegeven)] true = ["stort"] ∧ s.voorGestorteStof [("fabriek", .afgegeven)] false = ["stort"] ∧ later.voorGestorteZaak ["eigenaar"] = ["eigenaar"] ∧
    later.voorGestorteStof [("fabriek", .afgegeven)] true = [] ∧ later.voorGestorteStof [("fabriek", .afgegeven)] false = ["fabriek"] := by decide +kernel

/-- **Een legale stort bevrijdt alleen wie de stof daar bracht of liet brengen, niet wie haar verder had.** Is er geen aansprakelijke exploitant, dan blijft die ander over. Bij een illegale stort zijn beiden aansprakelijk. -/
theorem art6_176_lid5_perHouder (s : Stortschade) (h : s.aansprakelijke = []) : let houders := [("storter", Stortwijze.afgegeven), ("andere houder", .nietGestort)]
    s.voorGestorteStof houders true = ["andere houder"] ∧ s.voorGestorteStof houders false = ["storter", "andere houder"] := by
  simp [Stortschade.voorGestorteStof, Stortschade.voorGestorteZaak, Stortwijze.gestortOfDoenStorten, h]

/-! ## Mijnbouw (art. 6:177 en 6:177a) -/

/-- Wie een mijnbouwwerk aanlegt, laat aanleggen of gebruikt (art. 6:177 lid 2). -/
@[artikel "6:177" 2]
inductive Mijnbouwer where
  /-- Onder a: de houder van een vergunning volgens de Mijnbouwwet. -/
  | vergunninghouder
  | ondergeschikte
  /-- Hij werkt in opdracht van een ander. `opdrachtgeverHeeftVergunning`; zo niet: `wistOfBehoordeTeWeten` dat die ontbrak. -/
  | inOpdracht (opdrachtgeverHeeftVergunning wistOfBehoordeTeWeten : Bool)
  /-- Voor zichzelf, zonder vergunning. -/
  | zonderVergunning
  deriving DecidableEq, Repr

/-- Art. 6:177 lid 2: is hij exploitant? Leeskeuze: "daarmee niet bekend was of behoorde te zijn" slaat op het ontbreken van de vergunning bij de opdrachtgever. -/
@[artikel "6:177" 2]
def Mijnbouwer.exploitant : Mijnbouwer → Bool
  | .vergunninghouder | .zonderVergunning => true
  | .ondergeschikte => false
  | .inOpdracht v w => !v && w

vereist Mijnbouwwet art "1" voor Mijnbouwer omdat "art. 6:177 lid 1: wat een mijnbouwwerk is en wat delfstoffen zijn"
vereist Mijnbouwwet art "6" voor Mijnbouwer.exploitant omdat "art. 6:177 lid 2 onder a: de vergunning voor opsporen of winnen"
vereist Mijnbouwwet art "24b" voor Mijnbouwer.exploitant omdat "art. 6:177 lid 2 onder a: de vergunning voor aardwarmte"
vereist Mijnbouwwet art "25" voor Mijnbouwer.exploitant omdat "art. 6:177 lid 2 onder a: de vergunning voor het opslaan van stoffen"

/-- **Een boorbedrijf dat voor een vergunninghouder werkt, is geen exploitant.** Werkt het voor iemand zonder vergunning en had het dat moeten weten, dan wel. Een ondergeschikte is het nooit. -/
theorem art6_177_boorbedrijf (w : Bool) : (Mijnbouwer.inOpdracht true w).exploitant = false ∧ (Mijnbouwer.inOpdracht false w).exploitant = w ∧ Mijnbouwer.zonderVergunning.exploitant = true ∧ Mijnbouwer.ondergeschikte.exploitant = false := by cases w <;> decide

/-- Schade door mijnbouw (art. 6:177 lid 1). -/
@[artikel "6:177" 1, artikel "6:177" 3, artikel "6:177" 4]
inductive Mijnbouwschade where
  /-- Onder a: uitstroming van delfstoffen doordat de ontketende ondergrondse natuurkrachten niet zijn beheerst. `verlatenOp`: het werk is op die dag volgens de voorschriften verlaten. -/
  | uitstroming (gebeurtenis : Dag) (verlatenOp : Option Dag)
  /-- Onder b: beweging van de bodem. -/
  | bodembeweging (bekendOp : Dag)
  deriving DecidableEq, Repr

/-- Art. 6:177 lid 3 en 4: welke exploitanten betalen? Waren er tegelijk meer, dan allemaal, hoofdelijk (art. 6:182). Bij uitstroming telt wie het was toen het gebeurde, bij bodembeweging wie het was toen de schade bekend werd; na het verlaten of sluiten de laatste. Meer dan vijf jaar na het verlaten volgens de regels
is niemand meer aansprakelijk voor uitstroming; voor bodembeweging geldt zo'n grens niet. -/
@[artikel "6:177" 1, artikel "6:177" 3, artikel "6:177" 4]
def Mijnbouwschade.aansprakelijke (m : Mijnbouwschade) (exploitanten : List Gebruiksperiode) : List String := match m with
  | .uitstroming g v => if v.any (jarenLater · 5 < g) then [] else gebruikerOp exploitanten g
  | .bodembeweging b => gebruikerOp exploitanten b

/-- **Een gasveld dat al vijftig jaar dicht is, kan de laatste exploitant nog verzakkingsschade kosten, maar geen schade door een lek.** -/
theorem art6_177_naSluiting : let e : List Gebruiksperiode := [⟨["eerste"], 0⟩, ⟨["laatste"], 10⟩]
    (Mijnbouwschade.bodembeweging (Datum.nr ⟨2076, 1, 1⟩)).aansprakelijke e = ["laatste"] ∧ (Mijnbouwschade.uitstroming (Datum.nr ⟨2076, 1, 1⟩) (some (Datum.nr ⟨2026, 1, 1⟩))).aansprakelijke e = [] ∧
    (Mijnbouwschade.uitstroming (Datum.nr ⟨2031, 1, 1⟩) (some (Datum.nr ⟨2026, 1, 1⟩))).aansprakelijke e = ["laatste"] := by decide +kernel

/-- **Exploiteren twee bedrijven tegelijk een stortplaats of mijn, dan kan de benadeelde bij ieder de hele schade halen** (art. 6:182), ook als het tweede er later bij kwam. Werd de schade bekend voordat het erbij kwam, dan betaalt alleen het eerste. -/
theorem art6_182_tegelijk (schade : Nat) : let e : List Gebruiksperiode := [⟨["A"], 0⟩, ⟨["A", "B"], 10⟩]
    let s : Stortschade := { exploitanten := e, bekendOp := 20 }
    s.aansprakelijke = ["A", "B"] ∧ (Mijnbouwschade.bodembeweging 20).aansprakelijke e = ["A", "B"] ∧ (art6_180_en_182_verdeling s.aansprakelijke.length).map (·.teVorderen schade 2) = some (schade, 1) ∧ ({ s with bekendOp := 9 } : Stortschade).aansprakelijke = ["A"] :=
  ⟨by decide, by decide, rfl, by decide⟩

/-- **Voor de verjaring telt een andere dag dan voor de vraag wie betaalt**: de dertig jaar van art. 3:310 lid 2 lopen vanaf de gebeurtenis, niet vanaf het bekend worden. -/
theorem art6_177_metVerjaring (g b : Dag) (e : List Gebruiksperiode) : (Mijnbouwschade.bodembeweging b).aansprakelijke e = gebruikerOp e b ∧ (Vordering.milieuschade none g).laatsteDag = some (termijnEinde g 30) := ⟨rfl, rfl⟩

/-- Art. 6:177 lid 5: kan voor dezelfde gebeurtenis ook art. 6:173, 6:174 of 6:175 worden ingeroepen, dan rust ook die aansprakelijkheid op de exploitant, voor de schade door de uitstroming of bodembeweging. -/
@[artikel "6:177" 5]
def art6_177_lid5_wie {α : Type} (anders exploitant : α) (schadeDoorUitstromingOfBeweging : Bool) : α := if schadeDoorUitstromingOfBeweging then exploitant else anders

/-- Informatie over exploitatie, bodemstructuur en bodembeweging (art. 6:177 lid 6 en 7). -/
@[artikel "6:177" 6, artikel "6:177" 7]
structure Mijnbouwinformatie where
  /-- Nodig om te beoordelen of het verweer van de exploitant gegrond is. -/
  nodigVoorVerweer : Bool := true
  /-- Lid 6: de exploitant beschikt over de informatie. -/
  exploitantBeschikt : Bool := true
  /-- Lid 7: een publiekrechtelijke rechtspersoon of een instantie die hem adviseert, beschikt erover. -/
  overheidBeschikt : Bool := true
  /-- Lid 6: "op verzoek van de wederpartij". -/
  verzoekWederpartij : Bool := false
  /-- Lid 7: "op verzoek van de exploitant". -/
  verzoekExploitant : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:177 lid 6: moet de exploitant de wederpartij de informatie geven? Alleen "alle informatie waarover hij beschikt", en niet bij gewichtige redenen. -/
@[artikel "6:177" 6]
def Mijnbouwinformatie.vanExploitant (i : Mijnbouwinformatie) (gewichtigeRedenen : Bool) : Bool := i.nodigVoorVerweer && i.exploitantBeschikt && i.verzoekWederpartij && !gewichtigeRedenen

/-- Art. 6:177 lid 7 noemt alleen art. 5.1 en 5.2 van de Woo. Moet deze passage volgens een van die twee gesloten blijven? Art. 5.4, 5.4a en 8.8 tellen niet mee, ook niet de ruimere omschrijving van beleidsopvattingen voor informatie aan Kamerleden (art. 5.4a lid 2): feiten blijven feiten.
Leeskeuze: art. 5.1 en 5.2 zijn hier zelf de maatstaf, ook als art. 8.8 Woo ze opzijzet omdat een bepaling uit de bijlage geldt. Andere lezing: dan zijn zij niet van toepassing en houden zij ook hier niets gesloten. -/
@[artikel "6:177" 7]
def art6_177_lid7_gesloten (p : WetOpenOverheid.Passage) : Bool :=
  !({ p with lopendeFormatie := false, ondersteuningLid := false, bijlagebepaling := false, opvatting := p.opvatting.map ({ · with aanKamerlid := false }) } : WetOpenOverheid.Passage).moetOpenbaar

/-- **Bodemmetingen in een nota voor een Kamerlid blijven feiten**, die de gedupeerde dus kan krijgen, hoewel de Woo zelf ze in zo'n nota gesloten houdt. Een ambtelijke mening voor intern beraad blijft wel gesloten, aan wie zij ook is verstrekt. -/
theorem art6_177_lid7_kamerlid (k : Bool) : let nota (feit : Bool) : WetOpenOverheid.Passage := { opvatting := some { internBeraad := true, objectief := feit, aanKamerlid := k } }
    art6_177_lid7_gesloten (nota true) = false ∧ (nota true).moetOpenbaar = !k ∧ art6_177_lid7_gesloten (nota false) = true := by cases k <;> decide

/-- Art. 6:177 lid 7: staat informatie van een overheid of haar adviseurs ter beschikking van de wederpartij? "Onverminderd de artikelen 5.1 en 5.2" Woo: een passage die daarvoor gesloten moet blijven, komt er niet bij. Het verzoek komt volgens de tekst van de
exploitant. Leeskeuze: de andere uitzonderingen van de Woo (art. 5.4, 5.4a en 8.8) noemt dit lid niet, dus zij tellen hier niet. Andere lezing: wat volgens de Woo om welke reden ook gesloten is, blijft dat ook hier. -/
@[artikel "6:177" 7]
def Mijnbouwinformatie.vanOverheid (i : Mijnbouwinformatie) (p : WetOpenOverheid.Passage) : Bool := i.nodigVoorVerweer && i.overheidBeschikt && i.verzoekExploitant && !art6_177_lid7_gesloten p

/-- **De gedupeerde krijgt van de exploitant alleen wat die heeft, en pas als hij erom vraagt.** Metingen die nooit zijn gedaan, hoeft niemand te geven. Bij gewichtige redenen hoeft het ook niet. -/
theorem art6_177_lid6_beschikt (n b o w e r : Bool) : (Mijnbouwinformatie.mk n false o w e).vanExploitant r = false ∧ (Mijnbouwinformatie.mk n b o false e).vanExploitant r = false ∧ (Mijnbouwinformatie.mk false b o w e).vanExploitant r = false ∧
    (Mijnbouwinformatie.mk n b o w e).vanExploitant true = false ∧ (Mijnbouwinformatie.mk true true o true e).vanExploitant false = true := by
  simp [Mijnbouwinformatie.vanExploitant]

/-- **Wat de overheid over de bodem weet, krijgt de gedupeerde alleen als de exploitant erom vraagt en art. 5.1 en 5.2 van de Woo het toelaten.** Een eigen verzoek van de gedupeerde helpt volgens dit lid niet, en wat de overheid niet heeft, hoeft zij niet te geven. -/
theorem art6_177_lid7_woo (i : Mijnbouwinformatie) (p : WetOpenOverheid.Passage) (f l b : Bool) : (art6_177_lid7_gesloten p = true → i.vanOverheid p = false) ∧ ({ i with verzoekExploitant := false } : Mijnbouwinformatie).vanOverheid p = false ∧
    ({ i with overheidBeschikt := false } : Mijnbouwinformatie).vanOverheid p = false ∧ ({ i with nodigVoorVerweer := false } : Mijnbouwinformatie).vanOverheid p = false ∧
    ({ verzoekExploitant := true } : Mijnbouwinformatie).vanOverheid { lopendeFormatie := f, ondersteuningLid := l, bijlagebepaling := b } = true := by
  refine ⟨fun h => by simp [Mijnbouwinformatie.vanOverheid, h], by simp [Mijnbouwinformatie.vanOverheid], by simp [Mijnbouwinformatie.vanOverheid], by simp [Mijnbouwinformatie.vanOverheid], ?_⟩
  cases f <;> cases l <;> cases b <;> decide

/-- **Zakt een schuur door gaswinning scheef en valt er een pan af, dan betaalt de exploitant ook die**, niet de eigenaar van de schuur. -/
theorem art6_177_lid5_schuur : art6_177_lid5_wie "eigenaar schuur" "exploitant" true = "exploitant" ∧ art6_177_lid5_wie "eigenaar schuur" "exploitant" false = "eigenaar schuur" := by decide

/-- Schade in Groningen (art. 6:177a). -/
@[artikel "6:177a" 1, artikel "6:177a" 2, artikel "6:177a" 3]
structure Groningenschade where
  fysiekeSchadeAanGebouwOfWerk : Bool
  /-- Naar haar aard zou zij redelijkerwijs schade door bodembeweging door het Groningenveld, Norg of Grijpskerk kunnen zijn. -/
  kanBodembewegingZijn : Bool
  /-- Lid 3: zij ligt in een gebied dat bij algemene maatregel van bestuur is vastgesteld. -/
  inVastgesteldGebied : Bool := false
  /-- Lid 2: de exploitant vroeg om stukken die de benadeelde heeft, en kreeg geen inzage. -/
  stukkenGeweigerd : Bool := false
  /-- Lid 2: de exploitant kreeg genoeg gelegenheid om de schade te onderzoeken. -/
  onderzoekToegestaan : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:177a: kan de benadeelde zich beroepen op het vermoeden dat de mijnbouw de schade veroorzaakte? Leeskeuze: in een vastgesteld gebied (lid 3) hoeft niet meer te worden getoetst of de schade naar haar aard door bodembeweging kan zijn ontstaan; de
medewerking van lid 2 blijft nodig. -/
@[artikel "6:177a" 1, artikel "6:177a" 2, artikel "6:177a" 3]
def Groningenschade.vermoeden (s : Groningenschade) : Bool := s.fysiekeSchadeAanGebouwOfWerk && (s.kanBodembewegingZijn || s.inVastgesteldGebied) && !s.stukkenGeweigerd && s.onderzoekToegestaan

/-- Of de oorzaak vaststaat: het vermoeden, zolang de exploitant het niet weerlegt, of gewoon bewijs. -/
@[artikel "6:177a" 1]
def Groningenschade.oorzaakVast (s : Groningenschade) (bewezen weerlegd : Bool) : Bool := bewezen || (s.vermoeden && !weerlegd)

/-- **In Groningen moet de exploitant aantonen dat de scheur niet van de gaswinning komt; bij een ander gasveld moet de bewoner het omgekeerde bewijzen.** Wie de deskundige niet binnenlaat, verliest dat voordeel. -/
theorem art6_177a_scheur : let s : Groningenschade := ⟨true, true, false, false, true⟩
    s.oorzaakVast false false = true ∧ ({ s with kanBodembewegingZijn := false } : Groningenschade).oorzaakVast false false = false ∧ ({ s with onderzoekToegestaan := false } : Groningenschade).oorzaakVast false false = false ∧
    ({ s with onderzoekToegestaan := false } : Groningenschade).oorzaakVast true false = true := by decide

/-! ## Uitzonderingen (art. 6:178) -/

/-- Wat aansprakelijkheid volgens art. 6:175–6:177 uitsluit (art. 6:178). -/
@[artikel "6:178"]
inductive Uitsluitingsgrond where
  /-- a: gewapend conflict, burgeroorlog, opstand, onlusten, oproer of muiterij. -/
  | conflict
  /-- b: een uitzonderlijk, onvermijdelijk en onweerstaanbaar natuurgebeuren. `ondergrondseKrachten`: het zijn de ondergrondse natuurkrachten van art. 6:177 lid 1. -/
  | natuurgebeuren (ondergrondseKrachten : Bool)
  /-- c -/
  | overheidsbevel (uitsluitendDaardoor : Bool)
  /-- d: een handeling met een stof als bedoeld in art. 6:175 in het belang van de benadeelde zelf, waarbij het redelijk was hem aan het gevaar bloot te stellen. -/
  | belangBenadeelde (redelijkBlootgesteld : Bool)
  /-- e: uitsluitend door een derde met het opzet schade te veroorzaken. `ondergeschikteOfOpdrachtnemer`: voor deze derde is men volgens art. 6:170 of 6:171 aansprakelijk.
  Leeskeuze: "onverminderd het bepaalde in de artikelen 170 en 171" betekent dat opzet van zo iemand niet bevrijdt, zodat art. 6:175–6:177 blijven gelden. Andere lezing: zij vervallen ook dan, en alleen art. 6:170 of 6:171 zelf blijft over. -/
  | opzetDerde (uitsluitendDaardoor ondergeschikteOfOpdrachtnemer : Bool)
  /-- f: hinder, verontreiniging of andere gevolgen waarvoor ook bij bewust veroorzaken geen aansprakelijkheid volgens art. 6:162 was geweest. -/
  | toelaatbareHinder
  deriving DecidableEq, Repr

/-- De drie bronnen waarvoor art. 6:178 geldt: art. 6:175, 6:176 en 6:177. Voor roerende zaken, opstallen en dieren (art. 6:173, 6:174 en 6:179) geldt de lijst niet. -/
@[artikel "6:178"]
inductive Milieubron where
  | gevaarlijkeStof | stortplaats | mijnbouw
  deriving DecidableEq, Repr

/-- Art. 6:178: vervalt de aansprakelijkheid? Alleen onder b maakt de bron verschil. Onder d gaat het om de soort stof, niet om het artikel waarop de vordering steunt. -/
@[artikel "6:178"]
def Uitsluitingsgrond.sluitUit (u : Uitsluitingsgrond) (b : Milieubron) : Bool := match u with
  | .conflict | .toelaatbareHinder => true
  | .natuurgebeuren o => !(o && b == .mijnbouw)
  | .overheidsbevel x => x
  | .belangBenadeelde r => r
  | .opzetDerde x o => x && !o

/-- **Een aardbeving is voor een chemisch bedrijf overmacht, voor een gaswinner niet als zij uit zijn eigen boring komt.** Sabotage door een buitenstaander bevrijdt, sabotage door eigen personeel niet. -/
theorem art6_178_aardbeving : (Uitsluitingsgrond.natuurgebeuren true).sluitUit .gevaarlijkeStof = true ∧ (Uitsluitingsgrond.natuurgebeuren true).sluitUit .mijnbouw = false ∧ (Uitsluitingsgrond.natuurgebeuren false).sluitUit .mijnbouw = true ∧
    (Uitsluitingsgrond.opzetDerde true false).sluitUit .stortplaats = true ∧ (Uitsluitingsgrond.opzetDerde true true).sluitUit .stortplaats = false := by decide

/-- **Wie met een gevaarlijke stof de buurman zelf voor erger behoedt, is niet aansprakelijk als dat redelijk was**, ook niet als exploitant van een stortplaats of mijn. -/
theorem art6_178_belangBenadeelde (r : Bool) (b : Milieubron) : (Uitsluitingsgrond.belangBenadeelde r).sluitUit b = r := rfl

/-- **Oorlog, een bevel van de overheid en gewone hinder bevrijden bij alle drie de bronnen**, maar een bevel alleen als de schade uitsluitend daardoor ontstond, en opzet van een buitenstaander ook alleen dan. -/
theorem art6_178_voorAlleBronnen (x o : Bool) (b : Milieubron) : Uitsluitingsgrond.conflict.sluitUit b = true ∧ Uitsluitingsgrond.toelaatbareHinder.sluitUit b = true ∧ (Uitsluitingsgrond.overheidsbevel x).sluitUit b = x ∧ (Uitsluitingsgrond.opzetDerde false o).sluitUit b = false := ⟨rfl, rfl, rfl, rfl⟩

/-- **Een gasleiding onder de straat is van de leidingbeheerder, de leiding in huis niet** (art. 6:175 lid 3). -/
theorem art6_175_lid3_leiding : (Stofhouder.leidingbeheerder false).aansprakelijk .ingedeeld true = true ∧ (Stofhouder.leidingbeheerder true).aansprakelijk .ingedeeld true = false := by decide

/-- **Vijf jaar na het verlaten is de laatste dag voor schade door uitstroming**; een dag later is niemand meer aansprakelijk (art. 6:177 lid 3). Is het werk niet volgens de voorschriften verlaten, dan houdt het nooit op. -/
theorem art6_177_lid3_grens : let u (g : Datum) : Mijnbouwschade := .uitstroming g.nr (some (Datum.nr ⟨2026, 1, 1⟩))
    (u ⟨2031, 1, 1⟩).aansprakelijke [⟨["laatste"], 0⟩] = ["laatste"] ∧ (u ⟨2031, 1, 2⟩).aansprakelijke [⟨["laatste"], 0⟩] = [] ∧
    (Mijnbouwschade.uitstroming (Datum.nr ⟨2126, 1, 1⟩) none).aansprakelijke [⟨["laatste"], 0⟩] = ["laatste"] := by decide +kernel

end Wetgeving.BurgerlijkWetboek
