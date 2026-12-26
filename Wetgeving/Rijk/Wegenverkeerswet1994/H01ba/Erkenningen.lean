import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Toezicht
import Wetgeving.Rijk.Handelsregisterwet2007.H02.Inschrijving
import Wetgeving.Rijk.WetBibob.H01.Weigering
import Wetgeving.Rijk.WetJustitieleEnStrafvorderlijkeGegevens.H02.VerklaringOmtrentGedrag

/-!
# Wegenverkeerswet 1994, hoofdstuk IBA: erkenning van bedrijven (art. 4aua–4aui)

Bron: BWBR0006622, toestand 1 september 2026. Het hoofdstuk geldt sinds 1 januari 2026 (Stb. 2023, 195).
<https://wetten.overheid.nl/BWBR0006622/2026-09-01>

De Dienst Wegverkeer (RDW) kan bedrijven werk laten doen dat anders bij de dienst zelf ligt, zoals de apk of een auto op naam
zetten. Tot 2026 had elke erkenning een eigen paragraaf. Nu heeft elk bedrijf één basiserkenning en daarnaast een erkenning per
soort handeling. Welke handelingen dat zijn, staat in het Besluit erkenningen wegverkeer; daarom is de soort hier een parameter
`S`. Het overgangsrecht (art. 186c) staat in `H13/Overgangsrecht.lean`, de boete (art. 174d) in `H10/BoeteErkenningen.lean`.
-/

namespace Wetgeving.Wegenverkeerswet1994

/-! ## Basiserkenning en erkenningen voor specifieke handelingen (art. 1, 4aua en 4aud) -/

/-- De erkenningen van één persoon of bedrijf. -/
@[artikel "4aua" 1, artikel "4aud" 1]
structure Erkenningen (S : Type) where
  basis : Bool := false
  specifiek : List S := []
  deriving DecidableEq, Repr

/-- Art. 1 lid 1: "erkenninghouder": iemand met een basiserkenning "in combinatie met één of meer erkenningen voor specifieke
handelingen". -/
@[artikel "1" 1]
def art1_lid1_erkenninghouder {S : Type} (e : Erkenningen S) : Bool := e.basis && !e.specifiek.isEmpty

/-- Art. 4aua lid 2 en 4aud lid 1: de basiserkenning en de andere erkenningen bestaan alleen samen. -/
@[artikel "4aua" 2, artikel "4aud" 1]
def Erkenningen.samen {S : Type} (e : Erkenningen S) : Bool := e.basis == !e.specifiek.isEmpty

/-- Art. 4aua lid 2 en 4aud lid 1: wat iemand heeft nadat op een aanvraag is beslist. `voldoetBasis` is de uitkomst van
`Basisaanvraag.voldoet`, `voldoetEisen` zegt of aan de eisen voor die soort is voldaan (art. 4aud lid 2). -/
@[artikel "4aua" 2, artikel "4aud" 1, artikel "4aud" 2]
def Erkenningen.verleen {S : Type} (e : Erkenningen S) (voldoetBasis : Bool) (voldoetEisen : S → Bool) (gevraagd : List S) :
    Erkenningen S :=
  if e.basis || (voldoetBasis && !(gevraagd.filter voldoetEisen).isEmpty) then
    { basis := true, specifiek := e.specifiek ++ gevraagd.filter voldoetEisen }
  else e

/-- Art. 4auh lid 3: "Een erkenning voor specifieke handelingen vervalt indien de basiserkenning is ingetrokken." -/
@[artikel "4auh" 3]
def Erkenningen.basisIngetrokken {S : Type} (_ : Erkenningen S) : Erkenningen S := {}

/-- Art. 4auh lid 1 onder e: is de laatste erkenning voor specifieke handelingen weg, dan volgt de basiserkenning. -/
@[artikel "4auh" 1]
def Erkenningen.specifiekIngetrokken {S : Type} [DecidableEq S] (e : Erkenningen S) (s : S) : Erkenningen S :=
  { basis := e.basis && !(e.specifiek.filter (· != s)).isEmpty, specifiek := e.specifiek.filter (· != s) }

/-- **De twee soorten blijven altijd bij elkaar.** Verlenen en intrekken laten nooit een losse basiserkenning of een losse
andere erkenning achter. -/
theorem art4aua_altijdSamen {S : Type} [DecidableEq S] (e : Erkenningen S) (b : Bool) (f : S → Bool) (l : List S) (s : S)
    (h : e.samen = true) :
    (e.verleen b f l).samen = true ∧ e.basisIngetrokken.samen = true ∧ (e.specifiekIngetrokken s).samen = true := by
  obtain ⟨basis, sp⟩ := e
  refine ⟨?_, rfl, ?_⟩
  · cases basis <;> cases sp <;> simp_all [Erkenningen.samen, Erkenningen.verleen]
    split <;> simp_all
  · cases basis <;> cases sp <;> simp_all [Erkenningen.samen, Erkenningen.specifiekIngetrokken]

/-- Zonder basiserkenning is er geen enkel recht: wie haar verliest, is geen erkenninghouder meer en houdt niets over. -/
theorem art4auh_lid3_allesWeg {S : Type} [DecidableEq S] (e : Erkenningen S) (s : S) :
    art1_lid1_erkenninghouder e.basisIngetrokken = false ∧ e.basisIngetrokken.specifiek.contains s = false := by
  simp [art1_lid1_erkenninghouder, Erkenningen.basisIngetrokken]

/-- Art. 4aud lid 1, tweede zin: waarover de handelingen mogen gaan. -/
@[artikel "4aud" 1]
inductive Handelingsterrein where
  | registratieKentekenregister
  | kentekenplaten
  | keuringVoertuigen
  | inbouwOnderdelen
  deriving DecidableEq, Repr

/-- Art. 4aud lid 1: een algemene maatregel van bestuur mag deze handeling aanwijzen. `none`: zij gaat over iets anders.
`aardVerzetZich`: de aard van de handeling verzet zich ertegen dat een ander dan de RDW haar verricht (oordeel). -/
@[artikel "4aud" 1]
def art4aud_lid1_aanwijsbaar (terrein : Option Handelingsterrein) (aardVerzetZich : Bool) : Bool :=
  terrein.isSome && !aardVerzetZich

/-- De regering kan niet elke taak van de RDW uitbesteden: niet wat buiten de vier terreinen valt, en niet wat naar zijn aard bij de
dienst hoort. -/
theorem art4aud_lid1_grens (t : Option Handelingsterrein) (z : Bool) :
    art4aud_lid1_aanwijsbaar t z = true ↔ t.isSome = true ∧ z = false := by
  cases z <;> simp [art4aud_lid1_aanwijsbaar]

/-! ## De verklaring omtrent het gedrag (art. 4aub en 4auc) -/

/-- Art. 4aub lid 1 onder b en lid 4: een Nederlandse of een gelijkgestelde buitenlandse verklaring. -/
@[artikel "4aub" 1, artikel "4aub" 4]
inductive Gedragsverklaring where
  | nederlands (v : WetJustitieleEnStrafvorderlijkeGegevens.Verklaring)
  /-- Lid 4: afgegeven door een bevoegde instantie in de Europese Unie of een verdragsstaat, met een ten minste gelijkwaardig
  beschermingsniveau. -/
  | buitenlands (opgesteldOp : Dag) (bevoegdeInstantie euOfVerdragsstaat gelijkwaardig : Bool)
  deriving DecidableEq, Repr

/-- Art. 4aub lid 1 onder b, lid 4 en 4auc lid 1: een geldige verklaring "die niet ouder is dan twee maanden" op de dag dat zij
wordt overgelegd. -/
@[artikel "4aub" 1, artikel "4aub" 4, artikel "4auc" 1]
def Gedragsverklaring.voldoet (g : Gedragsverklaring) (overgelegd : Dag) : Bool :=
  match g with
  | .nederlands v => WetJustitieleEnStrafvorderlijkeGegevens.vogOpgesteldBinnen 2 v overgelegd
  | .buitenlands o bevoegd staat gelijk =>
    bevoegd && staat && gelijk && decide (o ≤ overgelegd) && decide (overgelegd ≤ Kalender.maandenLater o 2)

/-- Een aanvraag van een basiserkenning (art. 4aub). -/
@[artikel "4aub" 1]
structure Basisaanvraag where
  /-- Het nummer in het handelsregister. -/
  inschrijfnummer : Option Nat
  /-- Lid 2: een geval dat een ministeriële regeling vrijstelt van de inschrijving. -/
  vrijgesteldVanInschrijving : Bool := false
  verklaring : Option Gedragsverklaring
  bibob : WetBibob.Beoordeling := {}
  deriving Repr

/-- Art. 4aub lid 1 en 2: ingeschreven in het handelsregister (of vrijgesteld), een recente verklaring omtrent het gedrag en geen
weigeringsgrond uit art. 3 van de Wet Bibob. -/
@[artikel "4aub" 1, artikel "4aub" 2]
def Basisaanvraag.voldoet {Adres : Type} (a : Basisaanvraag) (register : List (Handelsregisterwet2007.Inschrijving Adres))
    (op : Dag) : Bool :=
  (a.vrijgesteldVanInschrijving ||
      a.inschrijfnummer.any (Handelsregisterwet2007.nummerVanOnderneming register · op)) &&
    a.verklaring.any (·.voldoet op) && !WetBibob.art3_grond a.bibob

/-- Niemand krijgt een basiserkenning zonder verklaring omtrent het gedrag, ook niet wie van de inschrijving is vrijgesteld. Een
grond uit de Wet Bibob houdt haar altijd tegen. -/
theorem art4aub_altijdNodig {Adres : Type} (a : Basisaanvraag) (r : List (Handelsregisterwet2007.Inschrijving Adres)) (op : Dag)
    (h : a.verklaring = none ∨ WetBibob.art3_grond a.bibob = true) : a.voldoet r op = false := by
  rcases h with h | h <;> simp [Basisaanvraag.voldoet, h]

set_option maxRecDepth 8000 in
/-- Een verklaring van 15 januari 2026 kan tot en met 15 maart worden overgelegd. De burgemeester geeft haar niet af. -/
theorem art4aub_tweeMaanden :
    (Gedragsverklaring.nederlands ⟨.minister, true, true, Datum.nr ⟨2026, 1, 15⟩⟩).voldoet (Datum.nr ⟨2026, 3, 15⟩) = true ∧
    (Gedragsverklaring.nederlands ⟨.minister, true, true, Datum.nr ⟨2026, 1, 15⟩⟩).voldoet (Datum.nr ⟨2026, 3, 16⟩) = false ∧
    (Gedragsverklaring.nederlands ⟨.burgemeester, true, true, Datum.nr ⟨2026, 1, 15⟩⟩).voldoet (Datum.nr ⟨2026, 1, 20⟩) = false ∧
    (Gedragsverklaring.buitenlands (Datum.nr ⟨2026, 1, 15⟩) true true true).voldoet (Datum.nr ⟨2026, 3, 16⟩) = false := by
  decide

/-- Art. 4auc lid 1: de laatste dag voor een nieuwe verklaring, "eens per drie jaar". `aanvang`: de dag waarop de termijn begint,
gewoonlijk de afgifte van de basiserkenning. `laatste`: de dag waarop daarna het laatst een verklaring is overgelegd.
Interpretatiekeuze: na elke verklaring begint een nieuwe termijn van drie jaar. De andere lezing, vaste tijdvakken van drie jaar
vanaf de afgifte, laat bijna zes jaar tussen twee verklaringen toe. -/
@[artikel "4auc" 1]
def art4auc_lid1_uiterlijk (aanvang laatste : Option Dag) : Option Dag := (laatste.or aanvang).map (Kalender.jarenLater · 3)

/-- Art. 4auc lid 1: op dag `nu` is de erkenninghouder niet te laat. -/
@[artikel "4auc" 1]
def art4auc_lid1_opTijd (aanvang laatste : Option Dag) (nu : Dag) : Bool :=
  (art4auc_lid1_uiterlijk aanvang laatste).all (fun d => decide (nu ≤ d))

/-! ## Bevoegde personen (art. 4aue) -/

/-- Art. 4aue lid 1 en 2: deze handeling mag door deze persoon worden verricht. Bij keuring en inbouw kan een algemene maatregel
van bestuur bepalen dat alleen bevoegde mensen het werk doen, zoals een apk-keurmeester. -/
@[artikel "4aue" 1, artikel "4aue" 2]
def art4aue_magUitvoeren (terrein : Handelingsterrein) (bevoegdheidVoorgeschreven heeftBevoegdheid : Bool) : Bool :=
  !((terrein == .keuringVoertuigen || terrein == .inbouwOnderdelen) && bevoegdheidVoorgeschreven) || heeftBevoegdheid

/-- Een keuring door iemand zonder de voorgeschreven bevoegdheid mag niet. Voor het kentekenregister kan de regering zo'n
bevoegdheid niet eisen. -/
theorem art4aue_alleenKeuringEnInbouw (v : Bool) :
    art4aue_magUitvoeren .keuringVoertuigen true false = false ∧
      art4aue_magUitvoeren .registratieKentekenregister v false = true := by cases v <;> decide

/-! ## Toezicht (art. 4aug) -/

/-- Art. 4aug lid 1: toezichthouder is de ambtenaar die de RDW bij besluit aanwijst, in de zin van art. 5:11 Awb. -/
@[artikel "4aug" 1]
def art4aug_lid1_toezichthouder {Voorschrift : Type} (besluitWerkt : Bool) (overErkenning : Voorschrift → Bool)
    (v : Voorschrift) : Bool :=
  Awb.art5_11_toezichthouder (some (.krachtensWettelijkVoorschrift besluitWerkt)) overErkenning v

/-- De toezichthouders van de RDW gaan alleen over de regels voor erkenningen en bevoegdheden, en pas als hun aanwijzing werkt. -/
theorem art4aug_grens {Voorschrift : Type} (w : Bool) (f : Voorschrift → Bool) (v : Voorschrift) :
    art4aug_lid1_toezichthouder w f v = (f v && w) := by
  simp [art4aug_lid1_toezichthouder, Awb.art5_11_toezichthouder]

/-! ## Intrekken en schorsen (art. 4auh) -/

/-- De feiten voor intrekking van een basiserkenning (art. 4auh lid 1). -/
@[artikel "4auh" 1]
structure BasisIntrekking where
  /-- a. -/
  opVerzoek : Bool := false
  /-- b: de gegevens waren zo onjuist of onvolledig dat anders zou zijn beslist. -/
  andersBeslistBijJuisteGegevens : Bool := false
  /-- c met art. 4auc lid 1: de aanvang van de termijn en de laatste verklaring. -/
  aanvang : Option Dag
  laatsteVerklaring : Option Dag := none
  /-- c met art. 4auc lid 2: na een bepaalde gebeurtenis is de verklaring niet binnen de termijn overgelegd. -/
  tussentijdseVerklaringGemist : Bool := false
  /-- d. -/
  bibob : WetBibob.Beoordeling := {}
  bibobVoorschriftGeschonden : Bool := false
  deriving Repr

/-- Art. 4auh lid 1: de RDW *moet* de basiserkenning op dag `nu` intrekken. Onder d verwijst naar "het geval en [...] de
voorwaarden, bedoeld in artikel 3" van de Wet Bibob. -/
@[artikel "4auh" 1]
def BasisIntrekking.verplicht {S : Type} (i : BasisIntrekking) (e : Erkenningen S) (nu : Dag) : Bool :=
  i.opVerzoek || i.andersBeslistBijJuisteGegevens || !art4auc_lid1_opTijd i.aanvang i.laatsteVerklaring nu ||
    i.tussentijdseVerklaringGemist || WetBibob.art3_intrekkingMogelijk i.bibob i.bibobVoorschriftGeschonden ||
    e.specifiek.isEmpty

/-- **Bibob is hier geen keuze.** De Wet Bibob laat het bestuursorgaan kiezen of het intrekt; deze wet maakt er een plicht van. -/
theorem art4auh_bibobVerplicht {S : Type} (i : BasisIntrekking) (e : Erkenningen S) (nu : Dag)
    (h : WetBibob.art3_grond i.bibob = true) : i.verplicht e nu = true := by
  simp [BasisIntrekking.verplicht, WetBibob.art3_intrekkingMogelijk, h]

set_option maxRecDepth 8000 in
/-- Wie op 1 februari 2026 een basiserkenning kreeg en geen nieuwe verklaring overlegt, raakt haar na 1 februari 2029 kwijt. -/
theorem art4auh_verklaringVergeten :
    let i : BasisIntrekking := { aanvang := some (Datum.nr ⟨2026, 2, 1⟩) }
    let e : Erkenningen Unit := ⟨true, [()]⟩
    i.verplicht e (Datum.nr ⟨2029, 2, 1⟩) = false ∧ i.verplicht e (Datum.nr ⟨2029, 2, 2⟩) = true := by decide

/-- Art. 4auh lid 4 en 5: een erkenning voor specifieke handelingen en een bevoegdheid *moet* de RDW intrekken op verzoek of bij
onjuiste gegevens. -/
@[artikel "4auh" 4, artikel "4auh" 5]
def art4auh_lid4_lid5_verplicht (opVerzoek andersBeslistBijJuisteGegevens : Bool) : Bool :=
  opVerzoek || andersBeslistBijJuisteGegevens

/-- Art. 4auh lid 6: de RDW *kan* intrekken of wijzigen als niet (meer) aan de eisen, voorwaarden of verplichtingen is voldaan. -/
@[artikel "4auh" 6]
def art4auh_lid6_mogelijk (voldoetAanEisen leeftVoorwaardenNa komtVerplichtingenNa : Bool) : Bool :=
  !(voldoetAanEisen && leeftVoorwaardenNa && komtVerplichtingenNa)

/-- Een schorsing vooraf (art. 4auh lid 7). -/
@[artikel "4auh" 7]
structure Schorsing where
  /-- Zij gaat vooraf aan intrekking op grond van lid 1 onder c of d, of lid 6. -/
  voorafAanIntrekking : Bool
  dagen : Nat
  deriving DecidableEq, Repr

/-- Art. 4auh lid 7: ten hoogste twaalf weken. -/
@[artikel "4auh" 7]
def Schorsing.toegestaan (s : Schorsing) : Bool := s.voorafAanIntrekking && decide (s.dagen ≤ weken 12)

/-- Art. 4auh lid 7: mag de erkenninghouder deze handeling nu verrichten? Een schorsing van de basiserkenning schorst de andere
erkenningen mee. -/
@[artikel "4auh" 7]
def Erkenningen.magNu {S : Type} [DecidableEq S] (e : Erkenningen S) (basisGeschorst : Bool) (geschorst : S → Bool) (s : S) : Bool :=
  e.basis && !basisGeschorst && e.specifiek.contains s && !geschorst s

/-- Tijdens een schorsing van de basiserkenning ligt alles stil, voor hooguit 84 dagen. -/
theorem art4auh_lid7_allesStil {S : Type} [DecidableEq S] (e : Erkenningen S) (g : S → Bool) (s : S) (x : Schorsing)
    (h : x.toegestaan = true) : e.magNu true g s = false ∧ x.dagen ≤ 84 := by
  simp only [Schorsing.toegestaan, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨by simp [Erkenningen.magNu], h.2⟩

/-- Art. 4auh lid 8: bij de intrekking kan de RDW een wachttijd voor een nieuwe aanvraag bepalen, van ten hoogste dertig maanden.
De eerste dag waarop een nieuwe aanvraag kan, of `none` als de wachttijd te lang is. -/
@[artikel "4auh" 8]
def art4auh_lid8_opnieuwVanaf (ingetrokken : Dag) (maanden : Nat) : Option Dag :=
  if maanden ≤ 30 then some (Kalender.maandenLater ingetrokken maanden) else none

set_option maxRecDepth 8000 in
/-- Na een intrekking op 1 juni 2026 kan iedereen uiterlijk op 1 december 2028 weer een aanvraag doen. -/
theorem art4auh_lid8_dertigMaanden :
    art4auh_lid8_opnieuwVanaf (Datum.nr ⟨2026, 6, 1⟩) 30 = some (Datum.nr ⟨2028, 12, 1⟩) ∧
      art4auh_lid8_opnieuwVanaf (Datum.nr ⟨2026, 6, 1⟩) 31 = none := by decide

/-- Intrekken moet of kan. Wie aan alles voldoet, niets vraagt en juiste gegevens gaf, houdt zijn erkenning voor specifieke
handelingen. -/
theorem art4auh_goedBedrijf : art4auh_lid4_lid5_verplicht false false = false ∧ art4auh_lid6_mogelijk true true true = false := by
  decide

/-! ## Doen alsof (art. 4aui) -/

/-- Waarvan iemand de indruk wekt dat hij het heeft. -/
@[artikel "4aui"]
inductive Titel (S B : Type) where
  | basiserkenning
  | erkenning (s : S)
  | bevoegdheid (b : B)
  deriving DecidableEq, Repr

/-- Art. 4aui: verboden is zich zo te gedragen, uit te laten of voor te doen dat de indruk kan worden gewekt "dat een zodanige
erkenning of bevoegdheid aan hem is verleend". Interpretatiekeuze: iemand mag niet doen alsof hij een titel heeft die hij mist, ook
niet als hij wel een andere heeft. Zie `art4aui_letterlijk` voor de andere lezing. -/
@[artikel "4aui"]
def art4aui_verboden {S B : Type} [DecidableEq S] [DecidableEq B] (verleend : List (Titel S B)) (indruk : Option (Titel S B)) :
    Bool :=
  indruk.any fun t => !verleend.contains t

/-- De andere lezing van art. 4aui: het verbod geldt alleen voor wie "niet een basiserkenning, erkenning voor specifieke
handelingen of bevoegdheid" heeft, dus voor wie helemaal niets heeft. -/
@[artikel "4aui"]
def art4aui_letterlijk {S B : Type} [DecidableEq S] [DecidableEq B] (verleend : List (Titel S B)) (indruk : Option (Titel S B)) :
    Bool :=
  verleend.isEmpty && indruk.isSome

/-- **De lezingen lopen uiteen** voor een bedrijf met de ene erkenning dat doet alsof het de andere heeft. Voor wie niets heeft, zijn
zij gelijk. Zie BEVINDINGEN.md. -/
theorem art4aui_tweeLezingen {S B : Type} [DecidableEq S] [DecidableEq B] (a b : S) (h : a ≠ b) (t : Option (Titel S B)) :
    art4aui_verboden (B := B) [.basiserkenning, .erkenning a] (some (.erkenning b)) = true ∧
      art4aui_letterlijk (B := B) [.basiserkenning, .erkenning a] (some (.erkenning b)) = false ∧
      art4aui_verboden [] t = art4aui_letterlijk [] t := by
  refine ⟨?_, rfl, ?_⟩
  · simp [art4aui_verboden, Ne.symm h]
  · cases t <;> simp [art4aui_verboden, art4aui_letterlijk]

end Wetgeving.Wegenverkeerswet1994
