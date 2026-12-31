import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtsvorderingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.VerenigingVanEigenaars

/-!
# Burgerlijk Wetboek Boek 5, titel 9, afdeling 4: de akte van splitsing wijzigen en de splitsing opheffen (art. 5:139–5:147)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

Bevoegd is steeds de kantonrechter van het arrondissement waarin het gebouw of het grootste deel ervan ligt.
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
  /-- Art. 2:42 lid 2, eerste zin: zoveel dagen vooraf ligt het woordelijke voorstel ter inzage, tot na de vergadering. -/
  dagenInzage : Nat
  deriving DecidableEq, Repr

/-- Alle stemmen zijn uitgebracht en alle zijn voor (art. 2:42 lid 3). -/
def Wijzigingsvergadering.voltalligEnUnaniem (w : Wijzigingsvergadering) : Bool := decide (0 < w.stemming.totaal) && w.stemming.voor == w.stemming.totaal && w.stemming.tegen == 0

/-- Art. 5:139 lid 2: is het besluit goed genomen? Vier vijfde van alle stemmen, vijftien dagen oproeping en de regels van art. 2:42. Leeskeuze: een voltallige en eenstemmige vergadering mag via art. 2:42 lid 3 ook de vijftien dagen overslaan; dan werken
alle eigenaars mee en is lid 1 ook vervuld. -/
@[artikel "5:139" 2]
def Wijzigingsvergadering.besluitVoldoet (w : Wijzigingsvergadering) : Bool :=
  w.stemming.vierVijfde w.grotereMeerderheid && (w.voltalligEnUnaniem || decide (15 ≤ w.dagenOproeping)) &&
    art2_42_voorbereiding w.voorstelVermeld w.voltalligEnUnaniem w.voltalligEnUnaniem false true true true w.dagenOproeping w.dagenInzage

/-- **Een gewone vereniging wijzigt haar statuten met zeven dagen oproeping, een flat haar akte met vijftien.** Vergeet het bestuur het voorstel te vermelden, dan is het besluit niet goed, tenzij iedereen er is en voorstemt. -/
theorem art5_139_vijftienDagen : let w : Wijzigingsvergadering := { stemming := ⟨8, 1, 10, none⟩, dagenOproeping := 14, dagenInzage := 5 }
    w.besluitVoldoet = false ∧ Wijzigingsvergadering.besluitVoldoet { w with dagenOproeping := 15 } = true ∧ art2_42_voorbereiding true false false false true true true 14 5 = true ∧
    Wijzigingsvergadering.besluitVoldoet { w with dagenOproeping := 15, voorstelVermeld := false } = false ∧ Wijzigingsvergadering.besluitVoldoet { w with stemming := ⟨10, 0, 10, none⟩, dagenOproeping := 1, voorstelVermeld := false } = true ∧
    Wijzigingsvergadering.besluitVoldoet { w with stemming := ⟨7, 0, 10, none⟩, dagenOproeping := 30 } = false := by decide

/-! ## Een machtiging in plaats van toestemming (art. 5:140 en 5:140a) -/

/-- Wie een machtiging vraagt (art. 5:140 lid 2 en 3 en 5:140a). -/
@[artikel "5:140" 2, artikel "5:140" 3, artikel "5:140a" 1, artikel "5:140a" 2]
inductive Machtigingsaanvrager where
  /-- Art. 5:140 lid 2: een of meer eigenaars met samen zoveel van de `totaal` stemmen. -/
  | eigenaars (stemmen totaal : Nat)
  /-- Art. 5:140 lid 3: twee eigenaars, of één met meer appartementen, voor een wijziging die alleen hun onderlinge grens verschuift, met hun aandelen of bijdragen. -/
  | onderlingeGrens (tweeOfMeerRechten uitsluitendGrens : Bool)
  /-- Art. 5:140a: de gemeente, voor een reglementswijziging die zij op grond van art. 5:127a voorstelde; `voor`: de stemmen van eigenaars die zich ervoor verklaarden. -/
  | gemeente (voorstelVolgens127a : Bool) (voor totaal : Nat)
  deriving DecidableEq, Repr

/-- Art. 5:140 lid 2 en 3 en 5:140a lid 2: kan deze aanvrager de machtiging krijgen? -/
@[artikel "5:140" 2, artikel "5:140" 3, artikel "5:140a" 1, artikel "5:140a" 2]
def Machtigingsaanvrager.ontvankelijk : Machtigingsaanvrager → Bool
  | .eigenaars stemmen totaal => decide (totaal ≤ 2 * stemmen)
  | .onderlingeGrens twee grens => twee && grens
  | .gemeente voorstel voor totaal => voorstel && decide (totaal ≤ 2 * voor)

/-- Art. 5:140 lid 1 en 5:140a lid 1: is de toestemming er, of vervangt een machtiging haar? -/
@[artikel "5:140" 1, artikel "5:140a" 1]
def toestemmingOfMachtiging (t : Toestemming) (aanvrager : Option Machtigingsaanvrager) : Bool := t.voldoende (aanvrager.any (·.ontvankelijk))

/-- **Eén dwarsligger houdt de verbouwing van de akte niet tegen, als de helft van de stemmen naar de rechter gaat; een dwarsligger met een goede reden wel.** Twee buren die een kast ruilen hebben die helft niet nodig. -/
theorem art5_140_dwarsligger (a : Option Machtigingsaanvrager) : toestemmingOfMachtiging (.geweigerd true) (some (.eigenaars 5 10)) = true ∧ toestemmingOfMachtiging (.geweigerd true) (some (.eigenaars 4 10)) = false ∧
    toestemmingOfMachtiging (.geweigerd false) a = false ∧ toestemmingOfMachtiging .geenVerklaring (some (.onderlingeGrens true true)) = true ∧ toestemmingOfMachtiging .geenVerklaring (some (.gemeente true 5 10)) = true ∧ toestemmingOfMachtiging .geenVerklaring (some (.gemeente false 10 10)) = false := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩
  simp [toestemmingOfMachtiging, Toestemming.voldoende, Toestemming.vervangbaar]

/-- Art. 5:140 lid 4, 5:140a lid 3 en 5:144 lid 3: iedereen wiens medewerking of toestemming nodig is, wordt bij name opgeroepen. -/
@[artikel "5:140" 4, artikel "5:140a" 3, artikel "5:144" 3]
def allenOpgeroepen (nodig opgeroepen : List String) : Bool := nodig.all opgeroepen.contains

/-! ## Is de wijziging gelukt? (art. 5:139 lid 1 en 5, 5:140b en 5:141) -/

/-- Een wijziging van de akte van splitsing (art. 5:139). -/
@[artikel "5:139" 1, artikel "5:139" 2, artikel "5:139" 3, artikel "5:139" 5]
structure Aktewijziging where
  /-- Lid 1: van elke eigenaar, met een machtiging als die is verzocht. -/
  medewerkingEigenaars : List (Toestemming × Option Machtigingsaanvrager)
  /-- Lid 2: het bestuur werkt mee na een besluit. -/
  besluit : Option Wijzigingsvergadering := none
  alleenReglement : Bool := false
  toestemmingen : List (Toestemmer × Toestemming × Option Machtigingsaanvrager) := []
  /-- Lid 5: een notariële akte met inschrijving. -/
  notarieelEnIngeschreven : Bool := true
  /-- Lid 5: de grens van een privégedeelte verandert; `some b`: `b` zegt of er een nieuwe tekening is die voldoet. -/
  tekeningBijGrenswijziging : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 5:139 lid 1 en 2: zijn de eigenaars gebonden, allen of via het bestuur? -/
@[artikel "5:139" 1, artikel "5:139" 2]
def Aktewijziging.eigenaarsAkkoord (w : Aktewijziging) : Bool := w.medewerkingEigenaars.all (fun (t, m) => toestemmingOfMachtiging t m) || w.besluit.any (·.besluitVoldoet)

/-- Art. 5:139 lid 3 en 4: is er alle vereiste toestemming van derden? -/
@[artikel "5:139" 3, artikel "5:139" 4]
def Aktewijziging.derdenAkkoord (w : Aktewijziging) : Bool := w.toestemmingen.all fun (wie, t, m) => !wie.nodig w.alleenReglement || toestemmingOfMachtiging t m

/-- Art. 5:139 lid 5: de wijziging werkt pas na akte en inschrijving, met een nieuwe tekening als een grens verschuift. -/
@[artikel "5:139" 5]
def Aktewijziging.totStand (w : Aktewijziging) : Bool := w.notarieelEnIngeschreven && w.tekeningBijGrenswijziging.getD true

/-- Art. 5:141 lid 1: ontbreekt een vereiste toestemming, dan is de wijziging vernietigbaar, niet nietig. -/
@[artikel "5:141" 1]
def Aktewijziging.geldigheid (w : Aktewijziging) : Geldigheid := if !w.totStand then .nietig else if w.eigenaarsAkkoord && w.derdenAkkoord then .geldig else .vernietigbaar

/-- **Ook met vier vijfde van de stemmen kan de wijziging sneuvelen op één vergeten bank.** Zij geldt dan tot de bank haar laat vernietigen. Een beslaglegger is bij een nieuw reglement niet nodig, wel bij een andere indeling. -/
theorem art5_139_bank : let w : Aktewijziging := { medewerkingEigenaars := [(.gegeven, none), (.geweigerd false, none)], besluit := some { stemming := ⟨8, 2, 10, none⟩, dagenOproeping := 15, dagenInzage := 5 } }
    w.geldigheid = .geldig ∧ Aktewijziging.geldigheid { w with toestemmingen := [(.beperktGerechtigde, .geenVerklaring, none)] } = .vernietigbaar ∧
    Aktewijziging.geldigheid { w with toestemmingen := [(.beslaglegger, .geenVerklaring, none)], alleenReglement := true } = .geldig ∧ Aktewijziging.geldigheid { w with toestemmingen := [(.beslaglegger, .geenVerklaring, none)] } = .vernietigbaar ∧
    Aktewijziging.geldigheid { w with besluit := none } = .vernietigbaar ∧ Aktewijziging.geldigheid { w with notarieelEnIngeschreven := false } = .nietig := by decide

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

/-- Art. 5:140b en 5:141: de afloop. `geenSchade`: de eiser lijdt geen schade. `vergoedingMetZekerheid`: hem is een redelijke schadeloosstelling aangeboden en er is voldoende zekerheid voor de betaling. -/
@[artikel "5:140b" 1, artikel "5:140b" 3, artikel "5:141" 1, artikel "5:141" 3]
def Wijzigingsaanval.afloop (a : Wijzigingsaanval) (ingesteld : Dag) (geenSchade vergoedingMetZekerheid : Bool) : Aanvalsafloop :=
  let magVorderen := match a with | .nietVoorgestemd voor _ => !voor | .toestemmingOntbrak _ => true
  if !magVorderen || isVerjaard a.laatsteDag ingesteld then .afgewezen else if geenSchade || vergoedingMetZekerheid then .rechterKanAfwijzen else .vernietigd

/-- **Wie thuisblijft kan het besluit nog aanvechten, wie voorstemde niet.** De eigenaar heeft drie maanden vanaf het besluit, ook als hij er niets van weet; de vergeten bank heeft een jaar vanaf de dag dat zij het hoort. -/
theorem art5_140b_thuisblijver : let b := Datum.nr ⟨2026, 3, 2⟩
    (Wijzigingsaanval.nietVoorgestemd false b).afloop (Datum.nr ⟨2026, 6, 2⟩) false false = .vernietigd ∧ (Wijzigingsaanval.nietVoorgestemd false b).afloop (Datum.nr ⟨2026, 6, 3⟩) false false = .afgewezen ∧
    (Wijzigingsaanval.nietVoorgestemd true b).afloop b false false = .afgewezen ∧ (Wijzigingsaanval.toestemmingOntbrak (some b)).afloop (Datum.nr ⟨2027, 3, 2⟩) false false = .vernietigd ∧
    (Wijzigingsaanval.toestemmingOntbrak none).afloop (Datum.nr ⟨2040, 1, 1⟩) false false = .vernietigd ∧ (Wijzigingsaanval.nietVoorgestemd false b).afloop b false true = .rechterKanAfwijzen := by decide +kernel

/-- **Na een besluit op 28 februari loopt de termijn tot het einde van mei** (art. 5:140b lid 2): zij begint op 1 maart. In 2026 is 31 mei een zondag, dus dan kan het nog op maandag 1 juni. -/
theorem art5_140b_lid2_maandeinde : (Wijzigingsaanval.nietVoorgestemd false (Datum.nr ⟨2023, 2, 28⟩)).laatsteDag = some (Datum.nr ⟨2023, 5, 31⟩) ∧ (Wijzigingsaanval.nietVoorgestemd false (Datum.nr ⟨2026, 2, 28⟩)).laatsteDag = some (Datum.nr ⟨2026, 6, 1⟩) ∧
    (Wijzigingsaanval.toestemmingOntbrak (some (Datum.nr ⟨2027, 2, 28⟩))).laatsteDag = some (Datum.nr ⟨2028, 2, 29⟩) := by decide +kernel

/-- Art. 5:142: rusten de rechten na de wijziging op de gewijzigde appartementen? Beperkte rechten en beslagen tenzij de akte van wijziging anders bepaalt, voorrechten altijd. -/
@[artikel "5:142" 1, artikel "5:142" 2]
def art5_142_blijftRusten (voorrecht akteWijzigingAnders : Bool) : Bool := voorrecht || !akteWijzigingAnders

/-- **De bank kan bij de wijziging haar hypotheek laten verplaatsen, maar het voorrecht van de vereniging voor achterstallige bijdragen gaat vanzelf mee** (art. 3:286). -/
theorem art5_142_voorrecht (jaar : Nat) : art5_142_blijftRusten (art3_286_bijdrageBevoorrecht jaar jaar) true = true ∧ art5_142_blijftRusten false true = false ∧ art5_142_blijftRusten false false = true := by simp [art5_142_blijftRusten, art3_286_bijdrageBevoorrecht]

/-! ## Opheffing (art. 5:143) -/

/-- Hoe de splitsing eindigt (art. 5:143). -/
@[artikel "5:143" 1, artikel "5:143" 2]
inductive OpheffingSplitsing where
  /-- Lid 1 onder a: een gesplitste erfpacht of opstal eindigt. `andereGoederen`: er zijn nog andere registergoederen in de splitsing; `nieuwRecht`: de eigenaars krijgen meteen een nieuw recht op dezelfde zaak. -/
  | rechtEindigt (andereGoederen nieuwRecht : Bool)
  /-- Lid 1 onder b: het onteigeningsvonnis is ingeschreven. -/
  | onteigening (heelPerceel anderePercelen vonnisIngeschreven : Bool)
  /-- Lid 2: bij akte. -/
  | bijAkte (w : Aktewijziging)
  deriving DecidableEq, Repr

/-- Art. 5:143: is de splitsing opgeheven? Bij akte gelden art. 5:139 lid 1 en 3, 5:140 en 5:141, maar niet het meerderheidsbesluit van art. 5:139 lid 2: zonder vereiste medewerking is de opheffing vernietigbaar. -/
@[artikel "5:143" 1, artikel "5:143" 2]
def OpheffingSplitsing.geldigheid : OpheffingSplitsing → Geldigheid
  | .rechtEindigt andere nieuw => if andere || nieuw then .nietig else .geldig
  | .onteigening heel andere ingeschreven => if heel && !andere && ingeschreven then .geldig else .nietig
  | .bijAkte w => Aktewijziging.geldigheid { w with besluit := none }

/-- **Vier vijfde kan de akte wijzigen, maar de flat niet opheffen**: daarvoor moeten alle eigenaars meewerken, of moet de rechter weigeraars vervangen. Loopt de erfpacht af zonder nieuw recht, dan eindigt de splitsing vanzelf. -/
theorem art5_143_vierVijfde : let w : Aktewijziging := { medewerkingEigenaars := [(.gegeven, none), (.geweigerd true, none)], besluit := some { stemming := ⟨9, 1, 10, none⟩, dagenOproeping := 20, dagenInzage := 10 } }
    w.geldigheid = .geldig ∧ (OpheffingSplitsing.bijAkte w).geldigheid = .vernietigbaar ∧ (OpheffingSplitsing.bijAkte { w with medewerkingEigenaars := [(.gegeven, none), (.geweigerd true, some (.eigenaars 9 10))] }).geldigheid = .geldig ∧
    (OpheffingSplitsing.rechtEindigt false false).geldigheid = .geldig ∧ (OpheffingSplitsing.rechtEindigt false true).geldigheid = .nietig ∧ (OpheffingSplitsing.onteigening true true true).geldigheid = .nietig := by decide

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

/-- Art. 5:144 lid 1: is de grond op dag `op` aanwezig? -/
@[artikel "5:144" 1]
def Bevelsgrond.aanwezig (g : Bevelsgrond) (op : Dag) : Bool := match g with
  | .akteVoldoetNiet a => !a.voldoet
  | .bestemmingBlijktNiet p => !p.kan
  | .wijktAfVanAkte volgens => !volgens
  | .nietVoltooid ingeschreven voltooid => decide (jarenLater ingeschreven 3 < op) && !voltooid.any (· ≤ jarenLater ingeschreven 3)
  | .rechtEindigtNaastAndere | .deelWeg | .overeenkomstVanAllen => true
  | .beschadigd herstel => !herstel

/-- Art. 5:144 lid 1 en 2: kan de kantonrechter het bevel geven, zo nodig onder voorwaarden? Alleen op verzoek van iemand wiens medewerking of toestemming voor wijziging of opheffing nodig is. -/
@[artikel "5:144" 1, artikel "5:144" 2]
def Bevelsgrond.bevelMogelijk (g : Bevelsgrond) (verzoekerMoetMeewerken : Bool) (op : Dag) : Bool := verzoekerMoetMeewerken && g.aanwezig op

/-- Art. 5:108 lid 2: de gronden c, d en h, waarbij de rechter een vordering tot nakoming kan aanhouden. -/
@[artikel "5:108" 2]
def Bevelsgrond.houdtNakomingAan : Bevelsgrond → Bool
  | .wijktAfVanAkte _ | .nietVoltooid .. | .overeenkomstVanAllen => true
  | _ => false

/-- **Staat de flat er drie jaar na de splitsing niet, dan kan een koper de rechter vragen de splitsing op te heffen.** Ingeschreven op 1 juni 2023: op 1 juni 2026 nog niet, een dag later wel. Een vergeten verzekeringsregel is al meteen genoeg voor
een bevel tot wijziging. -/
theorem art5_144_nietGebouwd : let i := Datum.nr ⟨2023, 6, 1⟩
    (Bevelsgrond.nietVoltooid i none).bevelMogelijk true (Datum.nr ⟨2026, 6, 1⟩) = false ∧ (Bevelsgrond.nietVoltooid i none).bevelMogelijk true (Datum.nr ⟨2026, 6, 2⟩) = true ∧ (Bevelsgrond.nietVoltooid i none).bevelMogelijk false (Datum.nr ⟨2026, 6, 2⟩) = false ∧
    (Bevelsgrond.akteVoldoetNiet { reglement := [], statuten := none }).bevelMogelijk true i = true ∧ (Bevelsgrond.beschadigd true).bevelMogelijk true i = false := by decide +kernel

/-- **Bouwt iemand anders dan de akte zegt, dan kan de buurman nakoming vragen en hij zelf wijziging van de akte**; de rechter mag de eerste zaak dan laten wachten op de tweede. Bij brandschade kan dat niet. -/
theorem art5_108_wachten : art5_108_nakoming false (Bevelsgrond.wijktAfVanAkte false).houdtNakomingAan = (true, true) ∧ art5_108_nakoming false (Bevelsgrond.beschadigd false).houdtNakomingAan = (true, false) := by decide

/-- Art. 5:145 lid 1: moeten de eigenaars het bevel uitvoeren? Zodra de beschikking in kracht van gewijsde is. De toestemming van art. 5:139 en 5:143 is dan niet nodig. Eerst de plicht, dan of toestemming nog nodig is. -/
@[artikel "5:145" 1]
def art5_145_uitvoeren (bevolen inKrachtVanGewijsde : Bool) : Bool × Bool := (bevolen && inKrachtVanGewijsde, !bevolen)

/-- Art. 5:145 lid 2 met 3:300 lid 1: wijst de kantonrechter een vertegenwoordiger aan, dan stelt hij diens salaris vast, ten laste van de vertegenwoordigde. `none`: er kan geen vertegenwoordiger zijn. -/
@[artikel "5:145" 2]
def art5_145_salaris (w : Weigering) (weigeraar : String) (salaris : Nat) : Option (String × Nat) := if w.middelen.contains .vertegenwoordiger then some (weigeraar, salaris) else none

/-- **Wie weigert te tekenen, betaalt degene die het voor hem doet.** -/
theorem art5_145_weigeraar (n : String) (s : Nat) : art5_145_salaris (.rechtshandeling false) n s = some (n, s) ∧ art5_145_salaris (.rechtshandeling true) n s = none ∧ art5_145_uitvoeren true false = (false, false) ∧ art5_145_uitvoeren true true = (true, false) := ⟨rfl, rfl, rfl, rfl⟩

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

/-- Art. 5:147 lid 2 en 4: geldt deze bepaling van art. 2:23–2:24 bij de vereffening? Niet art. 2:23 lid 1, derde zin, en lid 4, en 2:23c lid 1. -/
@[artikel "5:147" 2, artikel "5:147" 4]
def Boek2bepaling.geldtBijVereffeningVve (b : Boek2bepaling) : Bool := (b.artikel == 23 || b.artikel == 24) &&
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
