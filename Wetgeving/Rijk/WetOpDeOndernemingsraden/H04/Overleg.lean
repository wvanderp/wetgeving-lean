import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H02.Instelling
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H03.Werkwijze

/-!
# Wet op de ondernemingsraden, hoofdstuk IV (art. 23–23b en 24): het overleg

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>

Art. 23c, dat dit overleg voor onderdeelcommissies laat gelden, staat in `H05/Schakels.lean`.
-/

namespace Wetgeving.WetOpDeOndernemingsraden

/-! ## Bijeenkomen (art. 23 lid 1) -/

/-- Art. 23 lid 1: de laatste dag van de twee weken waarin raad en ondernemer bijeenkomen na een verzoek "onder opgave van redenen". `none`: het verzoek
noemt geen redenen. De Algemene termijnenwet verschuift een laatste dag in het weekend. -/
@[artikel "23" 1]
def art23_lid1_uiterlijk (verzoek : Dag) (metRedenen : Bool) : Option Dag :=
  if metRedenen then AlgemeneTermijnenwet.einddag verzoek (.weken 2) else none

/-- Een verzoek van maandag 21 december 2026 loopt af op maandag 4 januari 2027; een verzoek van vrijdag 11 december op tweede kerstdag en dan, omdat dat een
zaterdag is, op maandag de 28e. -/
example : (art23_lid1_uiterlijk (Datum.nr ⟨2026, 12, 21⟩) true).map Kalender.datumVan = some ⟨2027, 1, 4⟩ ∧
    (art23_lid1_uiterlijk (Datum.nr ⟨2026, 12, 11⟩) true).map Kalender.datumVan = some ⟨2026, 12, 28⟩ := by decide +kernel

/-- **Wie geen reden noemt, krijgt geen termijn**; met reden is er altijd een laatste dag, en die ligt minstens twee weken na het verzoek. -/
theorem art23_lid1_redenen (v e : Nat) : art23_lid1_uiterlijk v false = none ∧ (art23_lid1_uiterlijk v true = some e → v + 14 ≤ e) :=
  ⟨rfl, fun h => AlgemeneTermijnenwet.einddag_nietVroeger v 2 e h⟩

/-! ## Waarover (art. 23 lid 2) -/

/-- Waarover iemand in de overlegvergadering wil praten (art. 23 lid 2). -/
@[artikel "23" 2]
inductive Overlegonderwerp where
  /-- Een aangelegenheid die de onderneming betreft. -/
  | onderneming
  /-- Een publiekrechtelijke taak die een wettelijk voorschrift aan de ondernemer opdraagt: het beleid daarover. -/
  | publiekeTaakBeleid
  /-- De uitvoering van die taak. `raaktWerk`: zij betreft de werkzaamheden van het personeel. -/
  | publiekeTaakUitvoering (raaktWerk : Bool)
  | buitenOnderneming
  deriving DecidableEq, Repr

/-- Art. 23 lid 2, eerste en vierde volzin: kan het op de agenda? Dat ondernemer of raad overleg wenselijk vindt, is genoeg. -/
@[artikel "23" 2]
def Overlegonderwerp.bespreekbaar : Overlegonderwerp → Bool
  | .onderneming => true
  | .publiekeTaakUitvoering raaktWerk => raaktWerk
  | .publiekeTaakBeleid | .buitenOnderneming => false

/-- Art. 23 lid 2, tweede volzin, en 31d lid 6: vanaf honderd personen komen de beloningen jaarlijks op tafel. -/
@[artikel "23" 2, artikel "31d" 6]
def grensBeloning : Nat := 100

/-! ## Wie zit er aan tafel (art. 23 lid 4–6) -/

/-- Wie namens de ondernemer het overleg voert (art. 23 lid 4 en 5). -/
@[artikel "23" 4, artikel "23" 5]
inductive Overlegvoerder where
  | bestuurder
  | medebestuurder
  /-- Een commissaris, bestuurslid of ander uit art. 24 lid 2. -/
  | persoonArt24
  /-- Iemand die in de onderneming werkt; `bevoegd`: om namens de ondernemer met de raad te overleggen. -/
  | werkzaamPersoon (bevoegd : Bool)
  | buitenstaander
  deriving DecidableEq, Repr

/-- Waarom de bestuurder zich laat vervangen (art. 23 lid 5). -/
@[artikel "23" 5]
inductive Vervangingsreden where
  | verhindering | bepaaldOnderwerp
  deriving DecidableEq, Repr

/-- Art. 23 lid 4 en 5: mag deze persoon het overleg voeren? `reden = none`: niemand wordt vervangen. Bij meer bestuurders valt alleen een medebestuurder in,
bij één bestuurder iemand anders, en dan alleen bij verhindering. -/
@[artikel "23" 4, artikel "23" 5]
def Overlegvoerder.magVoeren (meerhoofdig : Bool) (reden : Option Vervangingsreden) : Overlegvoerder → Bool
  | .bestuurder => true
  | .medebestuurder => meerhoofdig && reden.isSome
  | .persoonArt24 => !meerhoofdig && reden == some .verhindering
  | .werkzaamPersoon bevoegd => !meerhoofdig && reden == some .verhindering && bevoegd
  | .buitenstaander => false

/-- **Een directeur kan een lastig onderwerp niet aan de personeelschef overlaten.** Is hij de enige bestuurder, dan moet hij zelf komen, tenzij hij is
verhinderd. -/
theorem directeur_zelf (v : Overlegvoerder) (h : v.magVoeren false (some .bepaaldOnderwerp) = true) : v = .bestuurder := by
  cases v <;> simp_all [Overlegvoerder.magVoeren]

/-- **Een adviseur van buiten kan nooit het woord voeren namens de ondernemer.** -/
theorem buitenstaander_nooit (m : Bool) (r : Option Vervangingsreden) : Overlegvoerder.buitenstaander.magVoeren m r = false := rfl

/-- Art. 23 lid 6: zich laten bijstaan kan wel ruimer: door iedereen uit de onderneming, ook zonder bevoegdheid. Een deskundige van buiten komt via art. 23a
lid 6. -/
@[artikel "23" 6, artikel "23a" 6]
def Overlegvoerder.magBijstaan (alsDeskundigeNodig : Bool) : Overlegvoerder → Bool
  | .buitenstaander => alsDeskundigeNodig
  | _ => true

/-- Wie mag voeren, mag ook bijstaan. -/
theorem voeren_bijstaan (v : Overlegvoerder) (m d : Bool) (r : Option Vervangingsreden) (h : v.magVoeren m r = true) : v.magBijstaan d = true := by
  cases v <;> simp_all [Overlegvoerder.magVoeren, Overlegvoerder.magBijstaan]

/-! ## De vergadering zelf (art. 23a en 23b) -/

/-- Een overlegvergadering (art. 23a en 23b). -/
@[artikel "23a" 1, artikel "23a" 2, artikel "23a" 3, artikel "23a" 4, artikel "23a" 5]
structure Overlegvergadering where
  /-- Lid 1: het aantal aanwezige raadsleden en het quorum uit het reglement. -/
  aanwezig : Nat
  quorum : Nat
  /-- Lid 2: wie leidt; `true`: de bestuurder of zijn vervanger, `false`: de voorzitter van de raad. -/
  geleidDoorBestuurder : Bool
  vorigeGeleidDoorBestuurder : Option Bool := none
  /-- Lid 2: ondernemer en raad spraken een andere regeling af. -/
  andereRegeling : Bool := false
  deriving DecidableEq, Repr

/-- Art. 23a lid 1: de vergadering kan doorgaan. -/
@[artikel "23a" 1]
def Overlegvergadering.kanDoorgaan (v : Overlegvergadering) : Bool := decide (v.quorum ≤ v.aanwezig)

/-- Art. 23a lid 2: "beurtelings geleid", tenzij anders is afgesproken. -/
@[artikel "23a" 2]
def Overlegvergadering.leidingInOrde (v : Overlegvergadering) : Bool := v.andereRegeling || v.vorigeGeleidDoorBestuurder != some v.geleidDoorBestuurder

/-- **De directeur kan niet elke keer voorzitten**, tenzij de raad dat goedvindt. -/
theorem leiding_omDeBeurt (v : Overlegvergadering) (h : v.vorigeGeleidDoorBestuurder = some true) (hb : v.geleidDoorBestuurder = true) :
    v.leidingInOrde = v.andereRegeling := by simp [Overlegvergadering.leidingInOrde, h, hb]

/-- Een van de twee partijen in het overleg. -/
@[artikel "23b" 1, artikel "23b" 2]
inductive Overlegpartij where
  | ondernemer | ondernemingsraad
  deriving DecidableEq, Repr

/-- Art. 23b lid 1: beide kunnen in de vergadering besluiten nemen. De raad beslist dan wel met zijn eigen quorum (art. 23a lid 1). -/
@[artikel "23b" 1]
def Overlegpartij.kanBesluiten (v : Overlegvergadering) (_ : Overlegpartij) : Bool := v.kanDoorgaan

/-- Art. 23b lid 2: de voorzitter moet schorsen zodra een van beide apart wil overleggen. -/
@[artikel "23b" 2]
def art23b_lid2_schorsen (wensen : List Overlegpartij) : Bool := !wensen.isEmpty

/-- **Zonder quorum beslist niemand, ook de ondernemer niet**, en één verzoek is genoeg voor een schorsing. -/
theorem vergadering_quorum (v : Overlegvergadering) (h : v.aanwezig < v.quorum) (p : Overlegpartij) :
    p.kanBesluiten v = false ∧ art23b_lid2_schorsen [p] = true := by
  refine ⟨?_, rfl⟩
  simp only [Overlegpartij.kanBesluiten, Overlegvergadering.kanDoorgaan, decide_eq_false_iff_not]; omega

/-- Art. 23a lid 4, tweede volzin: het verslag "behoeft de goedkeuring van de ondernemer en de ondernemingsraad". -/
@[artikel "23a" 4]
def art23a_lid4_verslagVast (goedkeuring : List Overlegpartij) : Bool := [Overlegpartij.ondernemer, .ondernemingsraad].all goedkeuring.contains

/-- **Geen van beide schrijft het verslag alleen.** Er staat pas iets vast als ondernemer én raad hebben goedgekeurd. -/
theorem verslag_beideNodig (l : List Overlegpartij) : art23a_lid4_verslagVast l = true ↔ ∀ p : Overlegpartij, p ∈ l := by
  simp only [art23a_lid4_verslagVast, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.contains_iff_mem]
  exact ⟨fun h p => by cases p <;> simp [h.1, h.2], fun h => ⟨h _, h _⟩⟩

/-- De secretaris van de vergadering is die van de raad, tenzij beiden een ander aanwijzen (art. 23a lid 3). -/
@[artikel "23a" 3]
def art23a_lid3_secretaris {Persoon : Type} (vanRaad : Persoon) (samenAangewezen : Option Persoon) : Persoon := samenAangewezen.getD vanRaad

/-- Zonder afspraak houdt de raad de pen vast. -/
theorem secretaris_vanRaad {P : Type} (p : P) : art23a_lid3_secretaris p none = p := rfl

/-! ## Voorstellen van de raad (art. 23 lid 3) -/

/-- Een voorstel dat de raad zelf doet (art. 23 lid 3). -/
@[artikel "23" 3]
structure Initiatiefvoorstel where
  onderwerp : Overlegonderwerp
  schriftelijk : Bool
  toegelicht : Bool
  /-- Hoe vaak er in een overlegvergadering over is gepraat. -/
  overlegmomenten : Nat
  deriving DecidableEq, Repr

/-- Art. 23 lid 3: de ondernemer kan over het voorstel beslissen: het is goed ingediend en er is minstens eenmaal over overlegd. -/
@[artikel "23" 3]
def Initiatiefvoorstel.magBeslissen (v : Initiatiefvoorstel) : Bool :=
  v.onderwerp.bespreekbaar && v.schriftelijk && v.toegelicht && decide (1 ≤ v.overlegmomenten)

/-- **De ondernemer kan een voorstel niet per brief afdoen.** Hij moet er eerst over praten. -/
theorem initiatief_eerstPraten (v : Initiatiefvoorstel) (h : v.overlegmomenten = 0) : v.magBeslissen = false := by simp [Initiatiefvoorstel.magBeslissen, h]

/-- Een voorstel over beleid dat de wet aan een overheidsorgaan opdraagt, valt buiten het recht van de raad. -/
theorem initiatief_publiekBeleid (v : Initiatiefvoorstel) (h : v.onderwerp = .publiekeTaakBeleid) : v.magBeslissen = false := by
  simp [Initiatiefvoorstel.magBeslissen, h, Overlegonderwerp.bespreekbaar]

/-! ## De algemene gang van zaken (art. 24) -/

/-- De rechtsvorm van de ondernemer, voor zover art. 24, 31, 31a en 31e haar onderscheiden. -/
@[artikel "24" 2, artikel "31a" 2]
inductive Rechtsvorm where
  | naamlozeVennootschap | beslotenVennootschap | cooperatie | onderlingeWaarborgmaatschappij
  /-- `titel9`: een vereniging of stichting als bedoeld in art. 2:360 lid 3 BW. -/
  | vereniging (titel9 : Bool)
  | stichting (titel9 : Bool)
  | natuurlijkePersoon
  /-- Een maatschap, of een vennootschap zonder rechtspersoonlijkheid. -/
  | personenvennootschap
  | publiekrechtelijkeRechtspersoon
  deriving DecidableEq, Repr

vereist BurgerlijkWetboek art "2:360" lid 3 voor Rechtsvorm omdat "art. 31a lid 2: welke verenigingen en stichtingen een jaarrekening volgens titel 9 maken"

/-- Wie bij de bespreking van de algemene gang van zaken aanwezig moet zijn (art. 24 lid 2). -/
@[artikel "24" 2]
inductive VerplichteAanwezige where
  | commissarissen
  /-- Bestuurders van een vennootschap die minstens de helft van de aandelen voor eigen rekening houdt. -/
  | bestuurMoeder
  | bestuursleden
  deriving DecidableEq, Repr

/-- De feiten over de ondernemer die art. 24 lid 2 en 3 gebruiken. -/
@[artikel "24" 2, artikel "24" 3]
structure Ondernemer where
  rechtsvorm : Rechtsvorm
  heeftCommissarissen : Bool := false
  /-- Het deel van de aandelen, in procenten, dat een andere vennootschap (in)direct voor eigen rekening houdt. -/
  aandelenAndereVennootschap : Nat := 0
  /-- Lid 3: het aantal ondernemingen met een ondernemingsraad van hem, of van zijn groep samen. -/
  raden : Nat := 1
  deriving DecidableEq, Repr

/-- Art. 24 lid 2 en 3: wie er minstens tweemaal per jaar bij moet zijn. Bij vijf of meer ondernemingsraden niemand, en ook niet als de raad daar in een
bepaald geval van afziet. -/
@[artikel "24" 2, artikel "24" 3]
def Ondernemer.aanwezig (o : Ondernemer) (raadZietAf : Bool) : Option VerplichteAanwezige :=
  if raadZietAf || decide (5 ≤ o.raden) then none
  else match o.rechtsvorm with
    | .naamlozeVennootschap | .beslotenVennootschap =>
      if decide (50 ≤ o.aandelenAndereVennootschap) then some .bestuurMoeder else if o.heeftCommissarissen then some .commissarissen else none
    | .cooperatie | .onderlingeWaarborgmaatschappij => if o.heeftCommissarissen then some .commissarissen else none
    | .vereniging _ | .stichting _ => some .bestuursleden
    | _ => none

/-- Art. 24 lid 2: wie er moest zijn, was er. -/
@[artikel "24" 2]
def Ondernemer.compleet (o : Ondernemer) (raadZietAf : Bool) (aanwezig : List VerplichteAanwezige) : Bool := (o.aanwezig raadZietAf).all aanwezig.contains

/-- **Bij een halve dochter komt het bestuur van de moeder**, niet de commissaris van de dochter zelf. Bij 49 procent blijft het de commissaris. -/
theorem dochter_moederAanTafel (c : Bool) :
    (Ondernemer.mk .beslotenVennootschap c 50 1).aanwezig false = some .bestuurMoeder ∧
    (Ondernemer.mk .beslotenVennootschap true 49 1).aanwezig false = some .commissarissen := by cases c <;> decide

/-- **Grote concerns hoeven niemand te sturen**: vanaf vijf ondernemingsraden vervalt de plicht. -/
theorem vijfRaden (o : Ondernemer) (h : 5 ≤ o.raden) (z : Bool) : o.aanwezig z = none := by simp [Ondernemer.aanwezig, h]

/-- Art. 24 lid 1: het minste aantal besprekingen van de algemene gang van zaken per jaar. -/
@[artikel "24" 1]
def art24_lid1_perJaar : Nat := 2

/-- Een bespreking van de algemene gang van zaken (art. 24 lid 1). -/
@[artikel "24" 1]
structure Jaarbespreking where
  /-- De ondernemer meldde welke besluiten als bedoeld in art. 25 en 27 hij voorbereidt. -/
  voornemensGemeld : Bool
  /-- Er is afgesproken wanneer en hoe de raad erbij wordt betrokken. -/
  betrokkenheidAfgesproken : Bool
  /-- Wie er aanwezig was. -/
  aanwezig : List VerplichteAanwezige
  deriving DecidableEq, Repr

/-- Art. 24 lid 1 en 2: het overleg over de algemene gang van zaken was in dit jaar in orde. -/
@[artikel "24" 1, artikel "24" 2]
def art24_voldaan (o : Ondernemer) (raadZietAf : Bool) (besprekingen : List Jaarbespreking) : Bool :=
  decide (art24_lid1_perJaar ≤ (besprekingen.filter fun b =>
    b.voornemensGemeld && b.betrokkenheidAfgesproken && o.compleet raadZietAf b.aanwezig).length)

/-- **Een bespreking waar de voorgeschreven gast ontbreekt, telt niet.** Een stichting waarvan het bestuur nooit komt, voldoet dus niet, hoe vaak er ook wordt
overlegd. -/
theorem art24_gastOntbreekt (n : Nat) (t : Bool) : art24_voldaan { rechtsvorm := .stichting t } false (List.replicate n ⟨true, true, []⟩) = false := by
  have : (List.replicate n (Jaarbespreking.mk true true [])).filter (fun b => b.voornemensGemeld && b.betrokkenheidAfgesproken &&
      (Ondernemer.mk (.stichting t) false 0 1).compleet false b.aanwezig) = [] := by
    simp [Ondernemer.compleet, Ondernemer.aanwezig]
  simp only [art24_voldaan, this]; rfl

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Een voorstel van de raad moet over de onderneming gaan, op papier staan en zijn toegelicht. -/
theorem initiatief_elkeEis (s t : Bool) (n : Nat) : (Initiatiefvoorstel.mk .onderneming s t (n + 1)).magBeslissen = (s && t) := by cases s <;> cases t <;> simp [Initiatiefvoorstel.magBeslissen, Overlegonderwerp.bespreekbaar]

/-- Een bespreking telt als de ondernemer zijn voornemens meldde en er is afgesproken hoe de raad meedoet; twee per jaar zijn genoeg, één niet. -/
theorem jaarbespreking_elkeEis (v b : Bool) : let o : Ondernemer := { rechtsvorm := .natuurlijkePersoon }
    art24_voldaan o false [⟨v, b, []⟩, ⟨true, true, []⟩] = (v && b) ∧ art24_voldaan o false [⟨true, true, []⟩] = false := by cases v <;> cases b <;> decide

/-- Bij één bestuurder valt alleen een bevoegd personeelslid in, en alleen bij verhindering; bij meer bestuurders een collega-bestuurder. -/
theorem vervanging_perBestuur (b : Bool) : (Overlegvoerder.werkzaamPersoon b).magVoeren false (some .verhindering) = b ∧ (Overlegvoerder.werkzaamPersoon b).magVoeren true (some .verhindering) = false ∧
    Overlegvoerder.persoonArt24.magVoeren false (some .verhindering) = true ∧ Overlegvoerder.medebestuurder.magVoeren true (some .bepaaldOnderwerp) = true := by cases b <;> decide

/-- Bij een coöperatie komt de commissaris, bij een stichting het bestuur, en bij een eenmanszaak niemand. De raad kan ervan afzien. -/
theorem aanwezigen_perRechtsvorm : (Ondernemer.mk .cooperatie true 0 1).aanwezig false = some .commissarissen ∧ (Ondernemer.mk .cooperatie false 0 1).aanwezig false = none ∧
    (Ondernemer.mk (.stichting false) false 0 4).aanwezig false = some .bestuursleden ∧ (Ondernemer.mk .natuurlijkePersoon false 0 1).aanwezig false = none ∧
    (Ondernemer.mk (.stichting false) false 0 4).aanwezig true = none := by decide

/-- De voorzitters wisselen elkaar af; de eerste keer maakt het niet uit wie begint. -/
theorem leiding_wissel (a q : Nat) (b : Bool) : (Overlegvergadering.mk a q b (some (!b)) false).leidingInOrde = true ∧ (Overlegvergadering.mk a q b none false).leidingInOrde = true := by
  cases b <;> exact ⟨rfl, rfl⟩

/-- Een adviseur van buiten kan de bestuurder bijstaan als hij als deskundige nodig is; anders niet. -/
theorem buitenstaander_alsDeskundige (n : Bool) : Overlegvoerder.buitenstaander.magBijstaan n = n ∧ (Overlegvoerder.werkzaamPersoon false).magBijstaan n = true := ⟨rfl, rfl⟩

end Wetgeving.WetOpDeOndernemingsraden
