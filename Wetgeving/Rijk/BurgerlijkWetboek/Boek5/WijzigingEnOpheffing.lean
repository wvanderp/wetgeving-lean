import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtsvorderingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.VerenigingVanEigenaars

/-!
# Burgerlijk Wetboek Boek 5, titel 9, afdeling 4: de akte van splitsing wijzigen en de splitsing opheffen (art. 5:139–5:147)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

Bevoegd is steeds de kantonrechter van het arrondissement waarin het gebouw of het grootste deel ervan ligt (`gebouwKantonrechter`).
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Wie moet meedoen (art. 5:139) -/

/-- Wie naast de eigenaars toestemming geeft (art. 5:139 lid 3). -/
@[artikel "5:139" 3, artikel "5:139" 4]
inductive Toestemmer where
  /-- Een beperkt gerechtigde op een appartementsrecht, zoals de bank. -/
  | beperktGerechtigde
  | beslaglegger
  /-- De grondeigenaar, bij een gesplitste erfpacht of opstal. -/
  | grondeigenaar
  /-- Een gerechtigde tot een erfdienstbaarheid; `verkort`: de wijziging verkort zijn recht. -/
  | erfdienstbaarheid (verkort : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:139 lid 3 en 4: is zijn toestemming nodig? Een beslaglegger niet als alleen het reglement wijzigt. -/
@[artikel "5:139" 3, artikel "5:139" 4]
def Toestemmer.nodig (t : Toestemmer) (alleenReglement : Bool) : Bool := match t with
  | .beperktGerechtigde | .grondeigenaar => true
  | .beslaglegger => !alleenReglement
  | .erfdienstbaarheid verkort => verkort

/-- De vergadering die over de wijziging besluit (art. 5:139 lid 2). -/
@[artikel "5:139" 2]
structure Wijzigingsvergadering where
  stemming : VveStemming
  /-- Een grotere meerderheid uit de akte, als breuk. -/
  grotereMeerderheid : Option (Nat × Nat) := none
  dagenOproeping : Nat
  /-- Art. 2:42 lid 1, eerste zin: de oproeping vermeldt het voorstel. -/
  voorstelVermeld : Bool := true
  /-- Art. 2:42 lid 2, eerste zin: zoveel dagen vooraf ligt het voorstel ter inzage. -/
  dagenInzage : Nat
  /-- Het afschrift bevat de voorgestelde wijziging "woordelijk". -/
  woordelijk : Bool := true
  /-- Het lag "op een daartoe geschikte plaats". -/
  geschiktePlaats : Bool := true
  /-- Het lag er "tot na afloop van de dag waarop de vergadering wordt gehouden". -/
  totNaDeDag : Bool := true
  deriving DecidableEq, Repr

/-- Alle stemmen zijn uitgebracht en alle zijn voor (art. 2:42 lid 3). -/
def Wijzigingsvergadering.voltalligEnUnaniem (w : Wijzigingsvergadering) : Bool := decide (0 < w.stemming.totaal) && w.stemming.voor == w.stemming.totaal && w.stemming.tegen == 0

/-- Art. 5:139 lid 2: is het besluit goed genomen? Vier vijfde van alle stemmen, vijftien dagen oproeping en de regels van art. 2:42. Leeskeuze: een voltallige en eenstemmige vergadering mag via art. 2:42 lid 3 ook de vijftien dagen overslaan; dan werken
alle eigenaars mee en is lid 1 ook vervuld. -/
@[artikel "5:139" 2]
def Wijzigingsvergadering.besluitVoldoet (w : Wijzigingsvergadering) : Bool :=
  w.stemming.vierVijfde w.grotereMeerderheid && (w.voltalligEnUnaniem || decide (15 ≤ w.dagenOproeping)) &&
    art2_42_voorbereiding w.voorstelVermeld w.voltalligEnUnaniem w.voltalligEnUnaniem false w.woordelijk w.geschiktePlaats w.totNaDeDag w.dagenOproeping w.dagenInzage

/-- **Een gewone vereniging wijzigt haar statuten met zeven dagen oproeping, een flat haar akte met vijftien.** Vergeet het bestuur het voorstel te vermelden, dan is het besluit niet goed, tenzij iedereen er is en voorstemt. -/
theorem art5_139_vijftienDagen : let w : Wijzigingsvergadering := { stemming := ⟨8, 1, 10, none⟩, dagenOproeping := 14, dagenInzage := 5 }
    w.besluitVoldoet = false ∧ Wijzigingsvergadering.besluitVoldoet { w with dagenOproeping := 15 } = true ∧ art2_42_voorbereiding true false false false true true true 14 5 = true ∧
    Wijzigingsvergadering.besluitVoldoet { w with dagenOproeping := 15, voorstelVermeld := false } = false ∧ Wijzigingsvergadering.besluitVoldoet { w with stemming := ⟨10, 0, 10, none⟩, dagenOproeping := 1, voorstelVermeld := false } = true ∧
    Wijzigingsvergadering.besluitVoldoet { w with stemming := ⟨7, 0, 10, none⟩, dagenOproeping := 30 } = false := by decide

/-- **Alleen een samenvatting ter inzage leggen is niet genoeg** (art. 5:139 lid 2 met 2:42 lid 2, eerste zin): het voorstel ligt er woordelijk, op een geschikte plaats, ten minste vijf dagen vooraf en tot na de dag van de vergadering. -/
theorem art5_139_lid2_terInzage : let w : Wijzigingsvergadering := { stemming := ⟨8, 1, 10, none⟩, dagenOproeping := 15, dagenInzage := 5 }
    w.besluitVoldoet = true ∧ Wijzigingsvergadering.besluitVoldoet { w with woordelijk := false } = false ∧ Wijzigingsvergadering.besluitVoldoet { w with geschiktePlaats := false } = false ∧ Wijzigingsvergadering.besluitVoldoet { w with totNaDeDag := false } = false ∧
    Wijzigingsvergadering.besluitVoldoet { w with dagenInzage := 4 } = false ∧ Wijzigingsvergadering.besluitVoldoet { w with grotereMeerderheid := some (9, 10) } = false := by decide

/-- **Voltallig en eenstemmig is pas wie alle stemmen voor heeft** (art. 2:42 lid 3): met één stem kan het al, zonder uitgebrachte stemmen niet, en één thuisblijver is genoeg om de oproeping weer nodig te maken, ook als niemand tegen is. -/
theorem art5_139_lid2_voltallig : let v (voor tegen totaal : Nat) := Wijzigingsvergadering.voltalligEnUnaniem { stemming := ⟨voor, tegen, totaal, none⟩, dagenOproeping := 0, dagenInzage := 0 }
    v 1 0 1 = true ∧ v 0 0 0 = false ∧ v 9 0 10 = false ∧ v 9 1 10 = false := by decide

/-! ## Een machtiging in plaats van toestemming (art. 5:140 en 5:140a) -/

/-- Waarover een wijziging van de akte gaat (art. 5:139 lid 4 en 5, 5:140 lid 3 en 5:140a lid 1). -/
@[artikel "5:139" 4, artikel "5:139" 5, artikel "5:140" 3]
inductive Wijzigingsstrekking where
  /-- Uitsluitend het reglement. -/
  | reglement
  /-- "Uitsluitend" de onderlinge begrenzing van privégedeelten, met of zonder een andere verhouding van de aandelen of bijdragen van die eigenaars; `tekeningVoldoet`: er is een nieuwe tekening volgens art. 5:109 lid 2. -/
  | onderlingeGrens (tekeningVoldoet : Bool)
  /-- Iets anders, of meer dan een van beide. `grens`: `some b` als ook de grens van een privégedeelte verandert; `b` zegt of er een nieuwe tekening is die voldoet. -/
  | anders (grens : Option Bool)
  deriving DecidableEq, Repr

/-- Wie een machtiging vraagt (art. 5:140 lid 2 en 3 en 5:140a). -/
@[artikel "5:140" 2, artikel "5:140" 3, artikel "5:140a" 1, artikel "5:140a" 2]
inductive Machtigingsaanvrager where
  /-- Art. 5:140 lid 2: een of meer eigenaars met samen zoveel van de `totaal` stemmen. -/
  | eigenaars (stemmen totaal : Nat)
  /-- Art. 5:140 lid 3: twee eigenaars, of één met meer appartementen (`tweeOfMeerRechten`), van wie de onderlinge grens verschuift. -/
  | onderlingeGrens (tweeOfMeerRechten : Bool)
  /-- Art. 5:140a: de gemeente. `gemachtigd127a`: zij deed het voorstel met een machtiging van art. 5:127a; `voor`: de stemmen van eigenaars die zich ervoor verklaarden. -/
  | gemeente (gemachtigd127a : Bool) (voorstel : Gemeentevoorstel) (voor totaal : Nat)
  deriving DecidableEq, Repr

/-- Art. 5:140 lid 2 en 3 en 5:140a lid 1 en 2: kan deze aanvrager voor deze wijziging een machtiging krijgen? Eigenaars met de helft van de stemmen voor elke wijziging, buren alleen als er niets anders verandert dan hun grens, de gemeente alleen voor het reglement. -/
@[artikel "5:140" 2, artikel "5:140" 3, artikel "5:140a" 1, artikel "5:140a" 2]
def Machtigingsaanvrager.ontvankelijk (a : Machtigingsaanvrager) (s : Wijzigingsstrekking) : Bool := match a, s with
  | .eigenaars stemmen totaal, _ => decide (totaal ≤ 2 * stemmen)
  | .onderlingeGrens twee, .onderlingeGrens _ => twee
  | .gemeente gemachtigd voorstel voor totaal, .reglement => gemachtigd && voorstel != .anders && decide (totaal ≤ 2 * voor)
  | _, _ => false

/-- Een verzoek om een machtiging, met de beslissing van de kantonrechter (art. 5:140 en 5:140a). -/
@[artikel "5:140" 1, artikel "5:140a" 1]
structure Splitsingsmachtiging where
  aanvrager : Machtigingsaanvrager
  /-- De kantonrechter heeft de machtiging verleend. Hij "kan" dat doen en hoeft het niet; zolang hij niet heeft beslist, is er geen machtiging. -/
  verleend : Bool
  deriving DecidableEq, Repr

/-- Art. 5:140 lid 1 en 5:140a lid 1: is de toestemming er, of vervangt een verleende machtiging haar? Alleen bij zwijgen of weigeren zonder redelijke grond, en op verzoek van iemand die haar kan krijgen. -/
@[artikel "5:140" 1, artikel "5:140a" 1]
def toestemmingOfMachtiging (t : Toestemming) (verzoek : Option Splitsingsmachtiging) (s : Wijzigingsstrekking) : Bool := t.voldoende (verzoek.any fun v => v.verleend && v.aanvrager.ontvankelijk s)

/-- Art. 5:140 lid 1–3 en 5:140a lid 1 en 2: kan deze kantonrechter de machtiging verlenen? De ander zwijgt of weigert zonder redelijke grond, de aanvrager kan haar vragen, en het gebouw ligt (grotendeels) in zijn arrondissement. Of hij haar verleent, beslist hij zelf. -/
@[artikel "5:140" 1, artikel "5:140a" 1]
def Machtigingsaanvrager.kanVerlenen (a : Machtigingsaanvrager) (t : Toestemming) (s : Wijzigingsstrekking) (ligging : List (String × Nat)) (arrondissement : String) : Bool := t.vervangbaar && a.ontvankelijk s && gebouwKantonrechter ligging arrondissement

/-- **De machtiging komt van de rechter van het gebouw**, niet van die van de woonplaats van de dwarsligger (art. 5:140 lid 1). Weigert hij met een goede reden, of vraagt minder dan de helft van de stemmen het, dan kan geen rechter haar geven. -/
theorem art5_140_lid1_kantonrechter (s : Wijzigingsstrekking) : let l := [("Rotterdam", 70), ("Den Haag", 30)]; let half := Machtigingsaanvrager.eigenaars 5 10
    half.kanVerlenen (.geweigerd true) s l "Rotterdam" = true ∧ half.kanVerlenen (.geweigerd true) s l "Den Haag" = false ∧ half.kanVerlenen (.geweigerd false) s l "Rotterdam" = false ∧ (Machtigingsaanvrager.eigenaars 4 10).kanVerlenen .geenVerklaring s l "Rotterdam" = false := ⟨rfl, rfl, rfl, rfl⟩

/-- **Eén dwarsligger houdt de verbouwing van de akte niet tegen, als de helft van de stemmen een machtiging van de rechter krijgt; een dwarsligger met een goede reden wel.** -/
theorem art5_140_dwarsligger (m : Option Splitsingsmachtiging) (s : Wijzigingsstrekking) : toestemmingOfMachtiging (.geweigerd true) (some ⟨.eigenaars 5 10, true⟩) s = true ∧ toestemmingOfMachtiging (.geweigerd true) (some ⟨.eigenaars 4 10, true⟩) s = false ∧
    toestemmingOfMachtiging .geenVerklaring (some ⟨.eigenaars 5 10, true⟩) s = true ∧ toestemmingOfMachtiging (.geweigerd false) m s = false ∧ toestemmingOfMachtiging .gegeven m s = true := by
  simp [toestemmingOfMachtiging, Toestemming.voldoende, Toestemming.vervangbaar, Machtigingsaanvrager.ontvankelijk]

/-- **Naar de rechter stappen is nog niet winnen** (art. 5:140 lid 1): zolang de kantonrechter niet heeft beslist, of als hij afwijst, ontbreekt de toestemming, wie het verzoek ook deed. -/
theorem art5_140_lid1_nietVerleend (a : Machtigingsaanvrager) (s : Wijzigingsstrekking) (b : Bool) : toestemmingOfMachtiging (.geweigerd b) (some ⟨a, false⟩) s = false ∧ toestemmingOfMachtiging .geenVerklaring (some ⟨a, false⟩) s = false ∧ toestemmingOfMachtiging .geenVerklaring none s = false := by
  simp [toestemmingOfMachtiging, Toestemming.voldoende]

/-- **Twee buren die een kast ruilen, hebben de helft van de stemmen niet nodig**, maar alleen als er verder niets verandert (art. 5:140 lid 3). Voor een ander reglement of een andere bestemming erbij helpt die weg niet. -/
theorem art5_140_lid3_kast (b : Bool) (g : Option Bool) : let m (twee : Bool) : Option Splitsingsmachtiging := some ⟨.onderlingeGrens twee, true⟩
    toestemmingOfMachtiging .geenVerklaring (m true) (.onderlingeGrens b) = true ∧ toestemmingOfMachtiging .geenVerklaring (m false) (.onderlingeGrens b) = false ∧ toestemmingOfMachtiging .geenVerklaring (m true) .reglement = false ∧ toestemmingOfMachtiging .geenVerklaring (m true) (.anders g) = false := by
  simp [toestemmingOfMachtiging, Toestemming.voldoende, Toestemming.vervangbaar, Machtigingsaanvrager.ontvankelijk]

/-- **De gemeente kan via de rechter het reglement laten wijzigen, niet de indeling van het gebouw** (art. 5:140a lid 1). Zij heeft een machtiging van art. 5:127a, een voorstel dat dat artikel toelaat en de helft van de stemmen achter zich nodig. -/
theorem art5_140a_reglement (b : Bool) (g : Option Bool) : let m (gemachtigd : Bool) (v : Gemeentevoorstel) (voor : Nat) (s : Wijzigingsstrekking) := toestemmingOfMachtiging .geenVerklaring (some ⟨.gemeente gemachtigd v voor 10, true⟩) s
    m true .bijdragenReservefonds 5 .reglement = true ∧ m true .bijdragenReservefonds 4 .reglement = false ∧ m false .bijdragenReservefonds 10 .reglement = false ∧ m true .anders 10 .reglement = false ∧ m true .bijdragenReservefonds 10 (.anders g) = false ∧ m true .bijdragenReservefonds 10 (.onderlingeGrens b) = false := by
  simp [toestemmingOfMachtiging, Toestemming.voldoende, Toestemming.vervangbaar, Machtigingsaanvrager.ontvankelijk]

/-- Art. 5:140 lid 4, 5:140a lid 3 en 5:144 lid 3: iedereen wiens medewerking of toestemming nodig is, wordt bij name opgeroepen. -/
@[artikel "5:140" 4, artikel "5:140a" 3, artikel "5:144" 3]
def allenOpgeroepen (nodig opgeroepen : List String) : Bool := nodig.all opgeroepen.contains

/-! ## Is de wijziging gelukt? (art. 5:139 lid 1 en 5, 5:140b en 5:141) -/

/-- Een wijziging van de akte van splitsing (art. 5:139). -/
@[artikel "5:139" 1, artikel "5:139" 2, artikel "5:139" 3, artikel "5:139" 5]
structure Aktewijziging where
  /-- Lid 1: van elke eigenaar, met het verzoek om een machtiging als dat er is. -/
  medewerkingEigenaars : List (Toestemming × Option Splitsingsmachtiging)
  /-- Lid 2: het bestuur werkt mee na een besluit. -/
  besluit : Option Wijzigingsvergadering := none
  strekking : Wijzigingsstrekking := .anders none
  toestemmingen : List (Toestemmer × Toestemming × Option Splitsingsmachtiging) := []
  /-- Lid 5: een notariële akte met inschrijving. -/
  notarieelEnIngeschreven : Bool := true
  deriving DecidableEq, Repr

/-- Art. 5:139 lid 1 en 2: zijn de eigenaars gebonden, allen of via het bestuur? -/
@[artikel "5:139" 1, artikel "5:139" 2]
def Aktewijziging.eigenaarsAkkoord (w : Aktewijziging) : Bool := (!w.medewerkingEigenaars.isEmpty && w.medewerkingEigenaars.all fun (t, m) => toestemmingOfMachtiging t m w.strekking) || w.besluit.any (·.besluitVoldoet)

/-- Art. 5:139 lid 3 en 4: is er alle vereiste toestemming van derden? -/
@[artikel "5:139" 3, artikel "5:139" 4]
def Aktewijziging.derdenAkkoord (w : Aktewijziging) : Bool := w.toestemmingen.all fun (wie, t, m) => !wie.nodig (w.strekking == .reglement) || toestemmingOfMachtiging t m w.strekking

/-- Art. 5:139 lid 5, tweede zin, met 5:109 lid 2: is er een nieuwe tekening die voldoet, als de grens van een privégedeelte verandert? -/
@[artikel "5:139" 5]
def Aktewijziging.tekeningInOrde (w : Aktewijziging) : Bool := match w.strekking with
  | .reglement => true
  | .onderlingeGrens voldoet => voldoet
  | .anders grens => grens.getD true

/-- Art. 5:139 lid 5, eerste zin: de wijziging komt tot stand door de akte en de inschrijving. Leeskeuze: een gebrek in de tekening houdt dat niet tegen, net als bij de splitsing zelf (`Splitsingsakte.ontstaan`); de bewaarder kan de inschrijving dan wel weigeren. Andere lezing: zonder goede
tekening is er geen wijziging. -/
@[artikel "5:139" 5]
def Aktewijziging.totStand (w : Aktewijziging) : Bool := w.notarieelEnIngeschreven

/-- Art. 5:141 lid 1: ontbreekt een vereiste toestemming, dan is de wijziging vernietigbaar, niet nietig. Leeskeuze: dat geldt ook als de medewerking van een eigenaar ontbreekt en er geen geldig besluit is. Art. 5:139 lid 1 spreekt van "medewerking", maar art. 5:141 verwijst voor de "toestemming"
naar heel art. 5:139, en art. 5:145 lid 1 noemt ook wat lid 1 van dat artikel vraagt "toestemming". Andere lezing: zonder medewerking van de eigenaars of het bestuur is er geen wijziging. Voor de opheffing geldt hetzelfde (art. 5:143 lid 2). Of de tekening voldoet, staat apart in `Aktewijziging.tekeningInOrde`. -/
@[artikel "5:141" 1]
def Aktewijziging.geldigheid (w : Aktewijziging) : Geldigheid := if !w.totStand then .nietig else if w.eigenaarsAkkoord && w.derdenAkkoord then .geldig else .vernietigbaar

/-- **Ook met vier vijfde van de stemmen kan de wijziging sneuvelen op één vergeten bank.** Zij geldt dan tot de bank haar laat vernietigen. Een beslaglegger is bij een nieuw reglement niet nodig, wel bij een andere indeling. -/
theorem art5_139_bank : let w : Aktewijziging := { medewerkingEigenaars := [(.gegeven, none), (.geweigerd false, none)], besluit := some { stemming := ⟨8, 2, 10, none⟩, dagenOproeping := 15, dagenInzage := 5 } }
    w.geldigheid = .geldig ∧ Aktewijziging.geldigheid { w with toestemmingen := [(.beperktGerechtigde, .geenVerklaring, none)] } = .vernietigbaar ∧
    Aktewijziging.geldigheid { w with toestemmingen := [(.beslaglegger, .geenVerklaring, none)], strekking := .reglement } = .geldig ∧ Aktewijziging.geldigheid { w with toestemmingen := [(.beslaglegger, .geenVerklaring, none)] } = .vernietigbaar ∧
    Aktewijziging.geldigheid { w with besluit := none } = .vernietigbaar ∧ Aktewijziging.geldigheid { w with notarieelEnIngeschreven := false } = .nietig ∧
    Aktewijziging.geldigheid { w with besluit := none, medewerkingEigenaars := [(.geweigerd true, some ⟨.eigenaars 9 10, false⟩)] } = .vernietigbaar ∧ Aktewijziging.geldigheid { w with besluit := none, medewerkingEigenaars := [] } = .vernietigbaar := by decide

/-- **De grondeigenaar moet altijd meedoen, de buurman met recht van overpad alleen als zijn pad smaller wordt** (art. 5:139 lid 3). Voor een nieuw reglement is alleen de beslaglegger niet nodig (lid 4). -/
theorem art5_139_lid3_overpad (r : Bool) : Toestemmer.grondeigenaar.nodig r = true ∧ Toestemmer.beperktGerechtigde.nodig r = true ∧ (Toestemmer.erfdienstbaarheid true).nodig r = true ∧ (Toestemmer.erfdienstbaarheid false).nodig r = false ∧ Toestemmer.beslaglegger.nodig r = !r := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Verschuift er een muur, dan hoort er een nieuwe tekening bij** (art. 5:139 lid 5), bij een nieuw reglement niet. Net als bij de splitsing zelf (`art5_111_gat`) bestaat de wijziging ook als die tekening niet deugt. -/
theorem art5_139_lid5_tekening (w : Aktewijziging) (b : Bool) : { w with strekking := .onderlingeGrens b }.tekeningInOrde = b ∧ { w with strekking := .anders (some b) }.tekeningInOrde = b ∧ { w with strekking := .anders none }.tekeningInOrde = true ∧ { w with strekking := .reglement }.tekeningInOrde = true ∧
    Aktewijziging.geldigheid { medewerkingEigenaars := [(.gegeven, none)], strekking := .onderlingeGrens false } = .geldig ∧ Splitsingsakte.ontstaan { reglement := [], statuten := none, tekeningVoldoet := false } true = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Wie de wijziging bij de rechter aanvecht (art. 5:140b en 5:141). -/
@[artikel "5:140b" 1, artikel "5:140b" 2, artikel "5:141" 1, artikel "5:141" 2]
inductive Wijzigingsaanval where
  /-- Art. 5:140b: een eigenaar die niet voor het meerderheidsbesluit stemde. -/
  | nietVoorgestemd (voorgestemd : Bool) (besluitOp : Dag)
  /-- Art. 5:141: wiens toestemming ontbrak; de dag waarop hij van de wijziging hoorde of een schriftelijke mededeling kreeg. `none`: nog geen van beide. -/
  | toestemmingOntbrak (bekendOp : Option Dag)
  deriving DecidableEq, Repr

/-- Art. 5:140b lid 2 en 5:141 lid 2: de laatste dag. De termijn begint op de dag na het besluit of de bekendheid. Eindigen de drie maanden in het weekend of op een feestdag, dan schuift het einde door (art. 1 van de Algemene termijnenwet); voor een termijn in jaren geldt dat niet (art. 4 onder a van die wet). -/
@[artikel "5:140b" 2, artikel "5:141" 2]
def Wijzigingsaanval.laatsteDag : Wijzigingsaanval → Option Dag
  | .nietVoorgestemd _ d => some (AlgemeneTermijnenwet.verschuif (termijnEindeMaanden d 3))
  | .toestemmingOntbrak d => d.map (termijnEinde · 1)

/-- Hoe de vordering afloopt: vernietigen, een keuze van de rechter, of niets. -/
@[artikel "5:140b" 3, artikel "5:141" 3]
inductive Aanvalsafloop where
  | vernietigd
  /-- De rechter mag afwijzen (lid 3 van beide artikelen). -/
  | rechterKanAfwijzen
  | afgewezen
  deriving DecidableEq, Repr

/-- Art. 5:140b en 5:141: de afloop. Verjaring telt alleen als de ander haar inroept en er geen afstand van deed (art. 3:322). `geenSchade`: de eiser lijdt geen schade. `vergoedingAangeboden` en `zekerheid`: hem is een redelijke schadeloosstelling aangeboden, en voor de betaling is
voldoende zekerheid gesteld. -/
@[artikel "5:140b" 1, artikel "5:140b" 2, artikel "5:140b" 3, artikel "5:141" 1, artikel "5:141" 2, artikel "5:141" 3]
def Wijzigingsaanval.afloop (a : Wijzigingsaanval) (ingesteld : Dag) (verjaringIngeroepen : Bool) (geenSchade vergoedingAangeboden zekerheid : Bool := false) (afstandOp : Option Dag := none) : Aanvalsafloop :=
  let magVorderen := match a with | .nietVoorgestemd voor _ => !voor | .toestemmingOntbrak _ => true
  let verjaard := art3_322_afgewezen (isVerjaard a.laatsteDag ingesteld) verjaringIngeroepen afstandOp (a.laatsteDag.elim 0 (· + 1))
  if !magVorderen || verjaard then .afgewezen else if geenSchade || (vergoedingAangeboden && zekerheid) then .rechterKanAfwijzen else .vernietigd

/-- **Wie thuisblijft kan het besluit nog aanvechten, wie voorstemde niet.** De eigenaar heeft drie maanden vanaf het besluit, ook als hij er niets van weet; de vergeten bank heeft een jaar vanaf de dag dat zij het hoort. -/
theorem art5_140b_thuisblijver : let b := Datum.nr ⟨2026, 3, 2⟩
    (Wijzigingsaanval.nietVoorgestemd false b).afloop (Datum.nr ⟨2026, 6, 2⟩) true = .vernietigd ∧ (Wijzigingsaanval.nietVoorgestemd false b).afloop (Datum.nr ⟨2026, 6, 3⟩) true = .afgewezen ∧
    (Wijzigingsaanval.nietVoorgestemd true b).afloop b false = .afgewezen ∧ (Wijzigingsaanval.toestemmingOntbrak (some b)).afloop (Datum.nr ⟨2027, 3, 2⟩) true = .vernietigd ∧ (Wijzigingsaanval.toestemmingOntbrak (some b)).afloop (Datum.nr ⟨2027, 3, 3⟩) true = .afgewezen ∧
    (Wijzigingsaanval.toestemmingOntbrak none).afloop (Datum.nr ⟨2040, 1, 1⟩) true = .vernietigd := by decide +kernel

/-- **Te laat is pas te laat als de ander erover begint** (art. 3:322 lid 1): de rechter past de verjaring van art. 5:140b lid 2 en 5:141 lid 2 niet uit zichzelf toe. Doet de ander na afloop van de termijn afstand van de verjaring, dan kan hij haar niet meer inroepen. -/
theorem art5_140b_lid2_nietVanzelf : let b := Datum.nr ⟨2026, 3, 2⟩; let laat := Datum.nr ⟨2026, 6, 3⟩
    (Wijzigingsaanval.nietVoorgestemd false b).afloop laat false = .vernietigd ∧ (Wijzigingsaanval.nietVoorgestemd false b).afloop laat true (afstandOp := some laat) = .vernietigd ∧ (Wijzigingsaanval.nietVoorgestemd false b).afloop laat true (afstandOp := some b) = .afgewezen ∧
    (Wijzigingsaanval.toestemmingOntbrak (some b)).afloop (Datum.nr ⟨2030, 1, 1⟩) false = .vernietigd := by decide +kernel

/-- **Wie geen schade lijdt of goed wordt schadeloosgesteld, kan nul op het rekest krijgen** (art. 5:140b lid 3 en 5:141 lid 3); een aanbod zonder zekerheid is niet genoeg. De rechter kan dan afwijzen, maar hoeft het niet. -/
theorem art5_141_lid3_schade (d op : Dag) (v z : Bool) : let a := Wijzigingsaanval.nietVoorgestemd false d; let t := Wijzigingsaanval.toestemmingOntbrak (some d)
    a.afloop op false true v z = .rechterKanAfwijzen ∧ t.afloop op false true v z = .rechterKanAfwijzen ∧ a.afloop op false false true true = .rechterKanAfwijzen ∧ t.afloop op false false true true = .rechterKanAfwijzen ∧ a.afloop op false false true false = .vernietigd ∧ t.afloop op false false false true = .vernietigd := by
  simp [Wijzigingsaanval.afloop, art3_322_afgewezen]

/-- **Na een besluit op 28 februari loopt de termijn tot het einde van mei** (art. 5:140b lid 2): zij begint op 1 maart. In 2026 is 31 mei een zondag, dus dan kan het nog op maandag 1 juni. -/
theorem art5_140b_lid2_maandeinde : (Wijzigingsaanval.nietVoorgestemd false (Datum.nr ⟨2023, 2, 28⟩)).laatsteDag = some (Datum.nr ⟨2023, 5, 31⟩) ∧ (Wijzigingsaanval.nietVoorgestemd false (Datum.nr ⟨2026, 2, 28⟩)).laatsteDag = some (Datum.nr ⟨2026, 6, 1⟩) ∧
    (Wijzigingsaanval.toestemmingOntbrak (some (Datum.nr ⟨2027, 2, 28⟩))).laatsteDag = some (Datum.nr ⟨2028, 2, 29⟩) := by decide +kernel

/-- Art. 5:142: rusten de rechten na de wijziging op de gewijzigde appartementen? Beperkte rechten en beslagen tenzij de akte van wijziging anders bepaalt, voorrechten altijd. -/
@[artikel "5:142" 1, artikel "5:142" 2]
def art5_142_blijftRusten (voorrecht akteWijzigingAnders : Bool) : Bool := voorrecht || !akteWijzigingAnders

/-- **De bank kan bij de wijziging haar hypotheek laten verplaatsen, maar het voorrecht van de vereniging voor achterstallige bijdragen gaat vanzelf mee** (art. 3:286). -/
theorem art5_142_voorrecht (jaar : Nat) : art5_142_blijftRusten (art3_286_bijdrageBevoorrecht jaar jaar) true = true ∧ art5_142_blijftRusten false true = false ∧ art5_142_blijftRusten false false = true := by simp [art5_142_blijftRusten, art3_286_bijdrageBevoorrecht]

/-! ## Opheffing (art. 5:143) -/

/-- Een akte die de splitsing opheft (art. 5:143 lid 2). -/
@[artikel "5:143" 2]
structure Opheffingsakte where
  /-- Van elke eigenaar, met het verzoek om een machtiging als dat er is. -/
  medewerkingEigenaars : List (Toestemming × Option Splitsingsmachtiging)
  toestemmingen : List (Toestemmer × Toestemming × Option Splitsingsmachtiging) := []
  notarieelEnIngeschreven : Bool := true
  deriving DecidableEq, Repr

/-- Art. 5:143 lid 2: de opheffing volgt art. 5:139 lid 1 en 3, 5:140 lid 1, 2 en 4 en 5:141. Dus geen meerderheidsbesluit (5:139 lid 2), geen vrijstelling voor beslagleggers (lid 4), geen tekening (lid 5), en ook geen machtiging op verzoek van twee buren (5:140 lid 3) of de gemeente (5:140a): een
opheffing is geen wijziging van het reglement en geen grenswijziging, zodat alleen eigenaars met de helft van de stemmen haar kunnen vragen (`Machtigingsaanvrager.ontvankelijk`). -/
@[artikel "5:143" 2]
def Opheffingsakte.alsWijziging (o : Opheffingsakte) : Aktewijziging := { medewerkingEigenaars := o.medewerkingEigenaars, toestemmingen := o.toestemmingen, notarieelEnIngeschreven := o.notarieelEnIngeschreven, besluit := none, strekking := .anders none }

/-- Hoe de splitsing eindigt (art. 5:143). -/
@[artikel "5:143" 1, artikel "5:143" 2]
inductive OpheffingSplitsing where
  /-- Lid 1 onder a: een gesplitste erfpacht of opstal eindigt. `andereGoederen`: er zijn nog andere registergoederen in de splitsing; `nieuwRecht`: de eigenaars krijgen meteen een nieuw recht op dezelfde zaak. -/
  | rechtEindigt (andereGoederen nieuwRecht : Bool)
  /-- Lid 1 onder b: het onteigeningsvonnis is ingeschreven. -/
  | onteigening (heelPerceel anderePercelen vonnisIngeschreven : Bool)
  /-- Lid 2: bij akte. -/
  | bijAkte (o : Opheffingsakte)
  deriving DecidableEq, Repr

/-- Art. 5:143: is de splitsing opgeheven? Zonder vereiste medewerking of toestemming is een opheffing bij akte vernietigbaar (art. 5:141). -/
@[artikel "5:143" 1, artikel "5:143" 2]
def OpheffingSplitsing.geldigheid : OpheffingSplitsing → Geldigheid
  | .rechtEindigt andere nieuw => if andere || nieuw then .nietig else .geldig
  | .onteigening heel andere ingeschreven => if heel && !andere && ingeschreven then .geldig else .nietig
  | .bijAkte o => o.alsWijziging.geldigheid

/-- **Vier vijfde kan de akte wijzigen, maar de flat niet opheffen**: daarvoor moeten alle eigenaars meewerken, of moet de rechter weigeraars vervangen. Loopt de erfpacht af zonder nieuw recht, dan eindigt de splitsing vanzelf. -/
theorem art5_143_vierVijfde : let nee : List (Toestemming × Option Splitsingsmachtiging) := [(.gegeven, none), (.geweigerd true, none)]; let na (verleend : Bool) : OpheffingSplitsing := .bijAkte { medewerkingEigenaars := [(.gegeven, none), (.geweigerd true, some ⟨.eigenaars 9 10, verleend⟩)] }
    Aktewijziging.geldigheid { medewerkingEigenaars := nee, besluit := some { stemming := ⟨9, 1, 10, none⟩, dagenOproeping := 20, dagenInzage := 10 } } = .geldig ∧ (OpheffingSplitsing.bijAkte { medewerkingEigenaars := nee }).geldigheid = .vernietigbaar ∧
    (na true).geldigheid = .geldig ∧ (na false).geldigheid = .vernietigbaar ∧ (OpheffingSplitsing.bijAkte { medewerkingEigenaars := [(.gegeven, none)], notarieelEnIngeschreven := false }).geldigheid = .nietig ∧
    (OpheffingSplitsing.rechtEindigt false false).geldigheid = .geldig ∧ (OpheffingSplitsing.rechtEindigt false true).geldigheid = .nietig ∧ (OpheffingSplitsing.rechtEindigt true false).geldigheid = .nietig ∧
    (OpheffingSplitsing.onteigening true false true).geldigheid = .geldig ∧ (OpheffingSplitsing.onteigening true true true).geldigheid = .nietig ∧ (OpheffingSplitsing.onteigening false false true).geldigheid = .nietig ∧ (OpheffingSplitsing.onteigening true false false).geldigheid = .nietig := by decide

/-- **Twee buren of de gemeente kunnen de flat niet via de rechter laten opheffen** (art. 5:143 lid 2 noemt 5:140 lid 3 en 5:140a niet), ook niet met een verleende machtiging. En een beslaglegger is altijd nodig, want ook 5:139 lid 4 geldt niet. -/
theorem art5_143_lid2_machtiging (v : Gemeentevoorstel) (voor totaal : Nat) (g t : Bool) : let o (a : Machtigingsaanvrager) : OpheffingSplitsing := .bijAkte { medewerkingEigenaars := [(.gegeven, none), (.geweigerd true, some ⟨a, true⟩)] }
    (o (.eigenaars 5 10)).geldigheid = .geldig ∧ (o (.onderlingeGrens t)).geldigheid = .vernietigbaar ∧ (o (.gemeente g v voor totaal)).geldigheid = .vernietigbaar ∧
    (OpheffingSplitsing.bijAkte { medewerkingEigenaars := [(.gegeven, none)], toestemmingen := [(.beslaglegger, .geenVerklaring, none)] }).geldigheid = .vernietigbaar := by
  refine ⟨by decide, ?_, ?_, by decide⟩ <;>
    simp [OpheffingSplitsing.geldigheid, Opheffingsakte.alsWijziging, Aktewijziging.geldigheid, Aktewijziging.totStand, Aktewijziging.eigenaarsAkkoord, toestemmingOfMachtiging, Toestemming.voldoende, Machtigingsaanvrager.ontvankelijk]

/-! ## Een bevel van de rechter (art. 5:144 en 5:145) -/

/-- De gronden voor een bevel tot wijziging of opheffing (art. 5:144 lid 1). -/
@[artikel "5:144" 1]
inductive Bevelsgrond where
  /-- a: de akte voldoet niet aan art. 5:111 en 5:112. -/
  | akteVoldoetNiet (a : Splitsingsakte)
  /-- b: uit inrichting of aanduiding blijkt de bestemming van een privégedeelte niet. -/
  | bestemmingBlijktNiet (p : Privegedeelte)
  /-- c: bouw of inrichting klopt niet (meer) met de akte. -/
  | wijktAfVanAkte (volgensAkte : Bool)
  /-- d: bij een splitsing vooraf (art. 5:107) is het gebouw niet binnen drie jaar na de inschrijving klaar; `voltooid`: de dag waarop dat gebeurde. -/
  | nietVoltooid (ingeschreven : Dag) (voltooid : Option Dag)
  /-- e: een gesplitste erfpacht of opstal eindigt terwijl er andere goederen zijn. -/
  | rechtEindigtNaastAndere
  /-- f: een deel is uitgewonnen of onteigend, of er is deels onbevoegd gesplitst. -/
  | deelWeg
  /-- g: het gebouw is ernstig beschadigd of (deels) gesloopt. -/
  | beschadigd (herstelBinnenRedelijkeTijd : Bool)
  /-- h: alle eigenaars hebben zich ertoe verbonden. -/
  | overeenkomstVanAllen
  deriving DecidableEq, Repr

/-- Art. 5:144 lid 1: is de grond op dag `op` aanwezig? Bij onder a tellen alleen de eisen van art. 5:111 en 5:112, niet die van art. 5:109 lid 2 aan de tekening. Bij onder d lopen de drie jaren "te rekenen vanaf de dag van de
inschrijving". Gekozen lezing: die dag zelf telt niet mee, zoals bij de drie jaren "te rekenen van de dag van de diefstal af" in art. 3:86 lid 3 (`Diefstal.opeisbaar`), zodat het op dezelfde datum drie jaar later nog kan. Andere lezing: die dag telt mee en de termijn is een dag eerder om, zoals
art. 1:46 is gelezen, dat van een datum spreekt. -/
@[artikel "5:144" 1]
def Bevelsgrond.aanwezig (g : Bevelsgrond) (op : Dag) : Bool := match g with
  | .akteVoldoetNiet a => !a.inhoudVoldoet
  | .bestemmingBlijktNiet p => !p.kan
  | .wijktAfVanAkte volgens => !volgens
  | .nietVoltooid ingeschreven voltooid => decide (termijnEinde ingeschreven 3 < op) && !voltooid.any (· ≤ termijnEinde ingeschreven 3)
  | .rechtEindigtNaastAndere | .deelWeg | .overeenkomstVanAllen => true
  | .beschadigd herstel => !herstel

/-- Art. 5:144 lid 1: kan de kantonrechter het bevel geven? Alleen op verzoek van iemand wiens medewerking of toestemming voor wijziging of opheffing nodig is. -/
@[artikel "5:144" 1]
def Bevelsgrond.bevelMogelijk (g : Bevelsgrond) (verzoekerMoetMeewerken : Bool) (op : Dag) : Bool := verzoekerMoetMeewerken && g.aanwezig op

/-- Art. 5:108 lid 2: de gronden c, d en h, waarbij de rechter een vordering tot nakoming kan aanhouden. -/
@[artikel "5:108" 2]
def Bevelsgrond.houdtNakomingAan : Bevelsgrond → Bool
  | .wijktAfVanAkte _ | .nietVoltooid .. | .overeenkomstVanAllen => true
  | _ => false

/-- **Staat de flat er drie jaar na de splitsing niet, dan kan een koper de rechter vragen de splitsing op te heffen.** Ingeschreven op 1 juni 2023: op 1 juni 2026 nog niet, een dag later wel. Een flat die op 1 juni klaar was, is op tijd, een die op 2 juni klaar was niet. Zo telt ook de termijn bij
diefstal (art. 3:86 lid 3): op dezelfde dag kan de bestolene nog opeisen. -/
theorem art5_144_nietGebouwd : let i := Datum.nr ⟨2023, 6, 1⟩; let laatste := Datum.nr ⟨2026, 6, 1⟩
    (Bevelsgrond.nietVoltooid i none).bevelMogelijk true laatste = false ∧ (Bevelsgrond.nietVoltooid i none).bevelMogelijk true (laatste + 1) = true ∧ (Bevelsgrond.nietVoltooid i none).bevelMogelijk false (laatste + 1) = false ∧
    (Bevelsgrond.nietVoltooid i (some laatste)).bevelMogelijk true (laatste + 9) = false ∧ (Bevelsgrond.nietVoltooid i (some (laatste + 1))).bevelMogelijk true (laatste + 9) = true ∧
    Diefstal.opeisbaar { gestolenOp := i } laatste = true ∧ Diefstal.opeisbaar { gestolenOp := i } (laatste + 1) = false := by decide +kernel

/-- **De schrikkeldag telt mee** (art. 5:144 lid 1 onder d): ingeschreven op 28 februari 2025, dan mag de flat op 29 februari 2028 klaar zijn. -/
theorem art5_144_schrikkeldag : let i := Datum.nr ⟨2025, 2, 28⟩
    (Bevelsgrond.nietVoltooid i none).aanwezig (Datum.nr ⟨2028, 2, 29⟩) = false ∧ (Bevelsgrond.nietVoltooid i none).aanwezig (Datum.nr ⟨2028, 3, 1⟩) = true := by decide +kernel

/-- **Een vergeten verzekeringsregel is al meteen genoeg voor een bevel tot wijziging** (art. 5:144 lid 1 onder a met 5:112 lid 1 onder d), hoewel de splitsing zelf dan bestaat (`art5_111_gat`). Vult een modelreglement het gat, dan is de grond er niet. Een beschadigd gebouw is alleen een grond als
herstel binnen redelijke tijd niet is te verwachten (onder g). -/
theorem art5_144_verzekeringVergeten (op : Dag) : let a : Splitsingsakte := { reglement := [.gezamenlijkeSchulden, .exploitatierekeningEnBijdragen, .gebruikGemeenschappelijkeGedeelten, .vereniging], statuten := some voorbeeldVveStatuten }
    (Bevelsgrond.akteVoldoetNiet a).bevelMogelijk true op = true ∧ (Bevelsgrond.akteVoldoetNiet { a with modelreglement := [.verzekering] }).bevelMogelijk true op = false ∧ a.ontstaan false = true ∧
    (Bevelsgrond.beschadigd true).bevelMogelijk true op = false ∧ (Bevelsgrond.beschadigd false).bevelMogelijk true op = true := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩ <;> simp only [Bevelsgrond.bevelMogelijk, Bevelsgrond.aanwezig] <;> decide

/-- **Elke grond van art. 5:144 lid 1 staat op zichzelf.** Klopt de bouw met de akte en blijkt de bestemming uit de inrichting, dan zijn grond b en c er niet; eindigt een recht, is een deel weg of hebben allen zich verbonden, dan wel. -/
theorem art5_144_lid1_gronden (op : Dag) (b : Bool) : (Bevelsgrond.wijktAfVanAkte b).aanwezig op = !b ∧ (Bevelsgrond.bestemmingBlijktNiet ⟨true, b, false⟩).aanwezig op = !b ∧ Bevelsgrond.rechtEindigtNaastAndere.aanwezig op = true ∧ Bevelsgrond.deelWeg.aanwezig op = true ∧
    Bevelsgrond.overeenkomstVanAllen.aanwezig op = true := by cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Een slordige tekening is op zichzelf geen reden voor een bevel tot wijziging** (art. 5:144 lid 1 onder a noemt art. 5:111 en 5:112, niet 5:109). Verwijst de omschrijving van de gedeelten naar die tekening en blijken de grenzen er niet uit, dan voldoet de omschrijving niet en is de grond er
wel. -/
theorem art5_144_lid1_tekening (op : Dag) : let a : Splitsingsakte := { reglement := Reglementsonderdeel.alle, statuten := some voorbeeldVveStatuten, tekeningVoldoet := false }
    a.voldoet = false ∧ (Bevelsgrond.akteVoldoetNiet a).aanwezig op = false ∧ (Bevelsgrond.akteVoldoetNiet { a with omschrijvingGedeelten := false }).aanwezig op = true := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp only [Bevelsgrond.aanwezig] <;> decide

/-- **Bouwt iemand anders dan de akte zegt, dan kan de buurman nakoming vragen en hij zelf wijziging van de akte**; de rechter mag de eerste zaak dan laten wachten op de tweede. Bij brandschade kan dat niet. -/
theorem art5_108_wachten : art5_108_nakoming false (Bevelsgrond.wijktAfVanAkte false).houdtNakomingAan = (true, true) ∧ art5_108_nakoming false (Bevelsgrond.beschadigd false).houdtNakomingAan = (true, false) := by decide

/-- Art. 5:144 lid 2 en 5:145 lid 1: moeten de eigenaars het bevel uitvoeren? Zodra de beschikking in kracht van gewijsde is, en vervuld is wat de rechter als voorwaarde stelde (`voorwaarden`: van elke of zij is vervuld). -/
@[artikel "5:144" 2, artikel "5:145" 1]
def art5_145_uitvoeren (bevolen inKrachtVanGewijsde : Bool) (voorwaarden : List Bool := []) : Bool := bevolen && inKrachtVanGewijsde && voorwaarden.all id

/-- Art. 5:145 lid 1, tweede zin: is de toestemming van art. 5:139 en 5:143 nog nodig? Gekozen lezing: "in dit geval" slaat op een bevel dat in kracht van gewijsde is. Loopt er nog hoger beroep, dan kan het bevel nog verdwijnen en blijft de toestemming nodig. Andere lezing: zij is al niet
meer nodig zodra het bevel is gegeven. Een voorwaarde van de rechter (art. 5:144 lid 2) maakt de toestemming niet weer nodig: de zin noemt haar niet. -/
@[artikel "5:145" 1]
def art5_145_toestemmingNodig (bevolen inKrachtVanGewijsde : Bool) : Bool := !(bevolen && inKrachtVanGewijsde)

/-- **Zolang het hoger beroep over het bevel loopt, hoeft niemand te tekenen, maar kan ook niemand de bank overslaan.** Is het bevel onaantastbaar, dan moeten de eigenaars meewerken en is de toestemming van de bank niet meer nodig. -/
theorem art5_145_lid1_hogerBeroep : (art5_145_uitvoeren true false, art5_145_toestemmingNodig true false) = (false, true) ∧ (art5_145_uitvoeren true true, art5_145_toestemmingNodig true true) = (true, false) ∧ (art5_145_uitvoeren false true, art5_145_toestemmingNodig false true) = (false, true) := by decide

/-- **De rechter kan bepalen dat eerst de verbouwing moet worden betaald** (art. 5:144 lid 2): tot aan elke voorwaarde is voldaan, hoeven de eigenaars niets te doen. De toestemming van de bank komt daarmee niet terug. -/
theorem art5_144_lid2_voorwaarde : art5_145_uitvoeren true true [true, false] = false ∧ art5_145_uitvoeren true true [true, true] = true ∧ art5_145_toestemmingNodig true true = false := by decide

/-- Art. 5:145 lid 2 met 3:300 lid 1: wijst de kantonrechter een vertegenwoordiger aan, dan stelt hij diens salaris vast, ten laste van de vertegenwoordigde. `none`: er kan geen vertegenwoordiger zijn. -/
@[artikel "5:145" 2]
def art5_145_salaris (w : Weigering) (weigeraar : String) (salaris : Nat) : Option (String × Nat) := if w.middelen.contains .vertegenwoordiger then some (weigeraar, salaris) else none

/-- **Wie weigert te tekenen, betaalt degene die het voor hem doet.** -/
theorem art5_145_weigeraar (n : String) (s : Nat) : art5_145_salaris (.rechtshandeling false) n s = some (n, s) ∧ art5_145_salaris (.rechtshandeling true) n s = none := ⟨rfl, rfl⟩

/-- Een oproeping die de bank vergeet, is niet volledig (art. 5:144 lid 3 en 5:140 lid 4). -/
theorem art5_144_bankVergeten : allenOpgeroepen ["A", "B", "bank"] ["A", "B"] = false ∧ allenOpgeroepen ["A", "B", "bank"] ["bank", "B", "A"] = true := by decide

/-! ## Na de opheffing (art. 5:146 en 5:147) -/

/-- Art. 5:146: beperkte rechten, beslagen en voorrechten op het appartement rusten na de opheffing op het aandeel van de gewezen eigenaar in de goederen. -/
@[artikel "5:146"]
def Appartementsrecht.lastRustNaOpheffingOp (a : Appartementsrecht) : Goed := .aandeel a.inGoed

/-- **De bank houdt haar hypotheek, maar kan er minder mee.** Een appartement kon zij zelf verkopen (art. 5:117 lid 1); een aandeel in een opgeheven splitsing niet meer zonder toestemming van de anderen (art. 3:190 lid 2). Daarom vraagt art. 5:143 lid 2 haar
toestemming voor de opheffing. -/
theorem art5_146_bank (a : Appartementsrecht) : a.lastRustNaOpheffingOp.registergoed = a.inGoed.registergoed ∧ Splitsingsbeschikking.appartementsrecht.kan = true ∧ (Gemeenschapssoort.appartementen true).bijzonder = true ∧
    art3_190_lid2_magVerkopen (.appartementen true) true false = some false ∧ Toestemmer.beperktGerechtigde.nodig false = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 5:147 lid 1: de opheffing ontbindt de vereniging van rechtswege. -/
@[artikel "5:147" 1]
def OpheffingSplitsing.ontbindtVereniging (o : OpheffingSplitsing) : Bool := o.geldigheid != .nietig

/-- Art. 5:147 lid 2 en 4: geldt deze bepaling van art. 2:23–2:24 bij de vereffening? Niet art. 2:23 lid 1, derde zin, en lid 4, en 2:23c lid 1. "De artikelen 23-24" loopt van 2:23 met 2:23a, 2:23b en 2:23c tot en met 2:24; art. 2:24a, over de dochtermaatschappij, hoort er niet bij. -/
@[artikel "5:147" 2, artikel "5:147" 4]
def Boek2bepaling.geldtBijVereffeningVve (b : Boek2bepaling) : Bool := (b.artikel == 23 || (b.artikel == 24 && b.letter == "")) &&
  !((b.artikel == 23 && b.letter == "" && ((b.lid == 1 && b.zin == 3) || b.lid == 4)) || (b.artikel == 23 && b.letter == "c" && b.lid == 1))

/-- Art. 5:147 lid 3: wat na de schulden overblijft gaat naar wie bij de opheffing eigenaar was, naar de aandelen van art. 5:113 lid 1, in plaats van naar statutaire gerechtigden of leden (art. 2:23b lid 1). -/
@[artikel "5:147" 3]
def vveOverschot (vermogen schulden : Nat) (v : Appartementsverdeling) : List Nat × Nat := art2_23b_verdeling false vermogen schulden v.delen [] false false

/-- **Het reservefonds gaat terug naar wie op het laatst eigenaar was**, ook als een vorige eigenaar er jaren in stortte. Er gaat niets naar de Staat zolang er eigenaars zijn. -/
theorem art5_147_reservefonds : vveOverschot 500000 200000 ⟨["A", "B"], some [1, 2]⟩ = ([100000, 200000], 0) ∧ vveOverschot 100000 200000 ⟨["A", "B"], none⟩ = ([0, 0], 0) ∧ (OpheffingSplitsing.rechtEindigt false false).ontbindtVereniging = true ∧
    (OpheffingSplitsing.rechtEindigt true false).ontbindtVereniging = false := by decide

/-- **Duikt er na de vereffening nog een schuldeiser op, dan kan de vereffening van een flat niet worden heropend, die van een gewone vereniging wel** (art. 2:23c lid 1). Toch laat art. 5:147 lid 4 de verlenging van de verjaring in art. 2:23c lid 2 staan, die op zo'n heropening is gebouwd. -/
theorem art5_147_heropening : Boek2bepaling.geldtBijVereffeningVve { artikel := 23, letter := "c", lid := 1 } = false ∧ Boek2bepaling.geldtBijVereffeningVve { artikel := 23, letter := "c", lid := 2 } = true ∧
    (art2_23c_heropening false true true true true false 300 200).1 = true ∧ Boek2bepaling.geldtBijVereffeningVve { artikel := 23, letter := "b", lid := 5 } = true ∧ Boek2bepaling.geldtBijVereffeningVve { artikel := 23, lid := 4 } = false := by decide

/-- **De bewaarplicht van art. 2:24 geldt bij de vereffening van een vereniging van eigenaars, art. 2:24a over dochtermaatschappijen hoort daar niet bij** (art. 5:147 lid 2). Van art. 2:23 lid 1 geldt alleen de derde zin niet. -/
theorem art5_147_lid2_bereik : ([1, 2, 3, 4].all fun l => Boek2bepaling.geldtBijVereffeningVve { artikel := 24, lid := l }) = true ∧ Boek2bepaling.geldtBijVereffeningVve { artikel := 24, letter := "a" } = false ∧ Boek2bepaling.geldtBijVereffeningVve { artikel := 22 } = false ∧
    Boek2bepaling.geldtBijVereffeningVve { artikel := 23, zin := 1 } = true ∧ Boek2bepaling.geldtBijVereffeningVve { artikel := 23, zin := 2 } = true ∧ Boek2bepaling.geldtBijVereffeningVve { artikel := 23, zin := 3 } = false := by decide

/-- Een taak bij de vereffening die op een plaats moet gebeuren (art. 5:147 lid 4). -/
@[artikel "5:147" 4]
inductive Vereffeningstaak where
  /-- De nederlegging van de rekening en het plan van verdeling (art. 2:23b lid 4). -/
  | nederlegging
  /-- De kantonrechter die een bewaarder benoemt (art. 2:24 lid 2). -/
  | bewaarderBenoemen
  /-- De rechter na het einde van de rechtspersoon (art. 995 lid 1, tweede volzin, Rv). -/
  | rechterNaEinde
  deriving DecidableEq, Repr

/-- Art. 5:147 lid 4: het arrondissement: bij een vereniging van eigenaars dat van het gebouw, bij een andere rechtspersoon dat van zijn woonplaats. -/
@[artikel "5:147" 4]
def Vereffeningstaak.arrondissement (_t : Vereffeningstaak) (vve : Bool) (vanGebouw vanWoonplaats : String) : String := if vve then vanGebouw else vanWoonplaats

vereist WetboekVanBurgerlijkeRechtsvordering art "995" lid 1 voor Vereffeningstaak.arrondissement omdat "art. 5:147 lid 4: de rechter nadat de rechtspersoon is opgehouden te bestaan"

/-- **De rechter van het gebouw beslist, ook als de vereniging haar zetel bij een beheerder in een andere stad heeft.** Benoemt hij een bewaarder, dan geldt verder art. 2:24. -/
theorem art5_147_rechter (t : Vereffeningstaak) : t.arrondissement true "Rotterdam" "Amsterdam" = "Rotterdam" ∧ t.arrondissement false "Rotterdam" "Amsterdam" = "Amsterdam" ∧ Boek2bepaling.geldtBijVereffeningVve { artikel := 24, lid := 2 } = true := ⟨rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
