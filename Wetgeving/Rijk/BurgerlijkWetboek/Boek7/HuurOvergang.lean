import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.WettelijkeVerdeling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurGebreken
import Wetgeving.Rijk.Opiumwet.H01.Sluiting

/-!
# Burgerlijk Wetboek Boek 7, titel 4, afdeling 4: overgang en einde van de huur (art. 7:226–7:231)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De gewone regels voor elke huur. Voor woonruimte en bedrijfsruimte gaan bij de opzegging afdeling 5 en 6 voor (`HuurEindeWoonruimte.lean`, `HuurBedrijfsruimte.lean`). Een einddag is de laatste dag van de huur.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Een nieuwe verhuurder (art. 7:226 en 7:227) -/

/-- Wat er met het verhuurde gebeurt (art. 7:226 lid 1 en 7:227). -/
@[artikel "7:226" 1, artikel "7:227"]
inductive Huurhandeling where
  /-- Overdracht van de zaak. -/
  | overdracht
  /-- Vestiging of overdracht van een beperkt recht. `zelfstandig`: het hangt niet aan een ander recht (art. 3:7). `overgedragen`: het recht bestond al en gaat naar een ander; anders wordt het nu gevestigd. -/
  | beperktRecht (r : Recht) (zelfstandig : Bool) (overgedragen : Bool := false)
  deriving DecidableEq, Repr

/-- Wie die handeling verricht (art. 7:226 lid 1 en 2). -/
@[artikel "7:226" 1, artikel "7:226" 2]
inductive Vervreemder where
  | verhuurder
  /-- Een schuldeiser van de verhuurder, zoals de bank bij een executieverkoop. -/
  | schuldeiserVanVerhuurder
  /-- Bijvoorbeeld de eigenaar, terwijl een ander de zaak verhuurde. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:226 lid 1 en 2: gaat de huur over op de verkrijger? Bij overdracht en bij een zelfstandig vruchtgebruik, erfpacht of opstal. Lid 2 stelt overdracht door een schuldeiser gelijk; dat is ook de overdracht van zo'n recht, want lid 1 noemt "overdracht" bij de zaak en bij het recht. Vestiging door een schuldeiser noemt lid 2 niet. -/
@[artikel "7:226" 1, artikel "7:226" 2]
def Huurhandeling.huurGaatOver (h : Huurhandeling) (door : Vervreemder) : Bool := match h, door with
  | .overdracht, .verhuurder | .overdracht, .schuldeiserVanVerhuurder => true
  | .beperktRecht r zelfstandig _, .verhuurder | .beperktRecht r zelfstandig true, .schuldeiserVanVerhuurder => zelfstandig && (r == .vruchtgebruik || r == .erfpacht || r == .opstal)
  | _, _ => false

/-- Een recht of verplichting van de verhuurder uit de huur (art. 7:226 lid 1 en 3). -/
@[artikel "7:226" 1, artikel "7:226" 3]
structure Huurverplichting where
  opeisbaar : Dag
  /-- Een recht van de verhuurder, zoals de huur innen; anders een verplichting. -/
  isRecht : Bool := false
  /-- Het beding houdt onmiddellijk verband met het gebruik van de zaak tegen de tegenprestatie. -/
  onmiddellijkVerband : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:226 lid 1 en 3: gaat dit recht of deze verplichting mee naar de verkrijger? Alleen wat na de overgang opeisbaar wordt. Leeskeuze: de eis van onmiddellijk verband geldt alleen voor verplichtingen: lid 3 zegt waardoor de verkrijger "wordt gebonden", en de rechten gaan volgens lid 1 zonder die grens over.
Andere lezing: lid 3 gaat over "bedingen", dus een beding zonder dat verband, zoals een plicht van de huurder om bier bij de verhuurder af te nemen, blijft helemaal buiten de overgang, ook de rechten eruit. -/
@[artikel "7:226" 1, artikel "7:226" 3]
def Huurverplichting.voorVerkrijger (v : Huurverplichting) (overgang : Dag) : Bool := decide (overgang < v.opeisbaar) && (v.isRecht || v.onmiddellijkVerband)

/-- **Koop breekt geen huur, ook niet als de bank het huis verkoopt.** Een hypotheek of een recht van overpad maakt niemand verhuurder, en verkoop door een eigenaar die zelf niet verhuurde ook niet. -/
theorem art7_226_koopBreektGeenHuur (z : Bool) (r : Recht) : Huurhandeling.overdracht.huurGaatOver .verhuurder = true ∧ Huurhandeling.overdracht.huurGaatOver .schuldeiserVanVerhuurder = true ∧
    (Huurhandeling.beperktRecht .erfpacht true).huurGaatOver .verhuurder = true ∧ (Huurhandeling.beperktRecht .opstal false).huurGaatOver .verhuurder = false ∧ (Huurhandeling.beperktRecht .hypotheek z).huurGaatOver .verhuurder = false ∧
    (Huurhandeling.beperktRecht .erfdienstbaarheid z).huurGaatOver .verhuurder = false ∧ Huurhandeling.overdracht.huurGaatOver .ander = false ∧ (Huurhandeling.beperktRecht r z).huurGaatOver .schuldeiserVanVerhuurder = false := by
  cases z <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Verhuurt een erfpachter het pand en verkoopt de bank zijn erfpacht, dan wordt de koper van de erfpacht verhuurder** (lid 2), net als bij verkoop van het pand zelf. Voor een vruchtgebruik en een zelfstandig opstalrecht geldt hetzelfde, voor een afhankelijk opstalrecht niet. -/
theorem art7_226_lid2_erfpachtExecutie (z : Bool) (r : Recht) : let koop (r : Recht) (z : Bool) (door : Vervreemder) := (Huurhandeling.beperktRecht r z true).huurGaatOver door
    koop .erfpacht true .schuldeiserVanVerhuurder = true ∧ koop .vruchtgebruik true .schuldeiserVanVerhuurder = true ∧ koop .opstal true .schuldeiserVanVerhuurder = true ∧ koop .opstal false .schuldeiserVanVerhuurder = false ∧
    koop .erfdienstbaarheid z .schuldeiserVanVerhuurder = false ∧ koop r z .ander = false ∧ koop r z .schuldeiserVanVerhuurder = koop r z .verhuurder := by
  cases z <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **De huurachterstand van vóór de verkoop blijft bij de oude eigenaar, de huur van daarna is voor de nieuwe.** Een afspraak over iets anders, zoals een koopoptie, bindt de nieuwe eigenaar niet vanzelf. -/
theorem art7_226_achterstand (o : Dag) : ({ opeisbaar := o } : Huurverplichting).voorVerkrijger o = false ∧ ({ opeisbaar := o + 1 } : Huurverplichting).voorVerkrijger o = true ∧
    ({ opeisbaar := o, isRecht := true } : Huurverplichting).voorVerkrijger o = false ∧ ({ opeisbaar := o + 1, isRecht := true } : Huurverplichting).voorVerkrijger o = true ∧
    ({ opeisbaar := o + 1, onmiddellijkVerband := false } : Huurverplichting).voorVerkrijger o = false := by simp [Huurverplichting.voorVerkrijger]

/-- **Van een afspraak die niets met de huur zelf te maken heeft, krijgt de koper wel de voordelen en niet de lasten**: hij kan vorderen wat de huurder na de overgang aan de verhuurder verschuldigd wordt, maar hoeft een los toegezegde dienst niet te leveren (lid 1 en 3). -/
theorem art7_226_lid3_alleenGebonden (o : Dag) (r v : Bool) : ({ opeisbaar := o + 1, isRecht := r, onmiddellijkVerband := v } : Huurverplichting).voorVerkrijger o = (r || v) ∧
    ({ opeisbaar := o, isRecht := r, onmiddellijkVerband := v } : Huurverplichting).voorVerkrijger o = false := by simp [Huurverplichting.voorVerkrijger]

/-- Art. 7:227: moet de houder van een beperkt recht dat niet onder art. 7:226 valt, een gebruik nalaten dat de huurder hindert? `door`: wie het recht vestigde of overdroeg. Doet een ander dan de verhuurder dat, dan valt ook een erfpacht niet onder art. 7:226. -/
@[artikel "7:227"]
def Huurhandeling.moetNalaten (h : Huurhandeling) (belemmertHuurder : Bool) (door : Vervreemder := .verhuurder) : Bool := match h with
  | .beperktRecht r _ _ => art3_8_beperkt r && !h.huurGaatOver door && belemmertHuurder
  | .overdracht => false

/-- **De buurman met een nieuw recht van overpad moet om de huurder heen lopen.** Een nieuwe erfpachter hoeft dat niet uit te stellen: hij is zelf verhuurder geworden. -/
theorem art7_227_overpad : (Huurhandeling.beperktRecht .erfdienstbaarheid false).moetNalaten true = true ∧ (Huurhandeling.beperktRecht .erfdienstbaarheid false).moetNalaten false = false ∧
    (Huurhandeling.beperktRecht .erfpacht true).moetNalaten true = false ∧ (Huurhandeling.beperktRecht .opstal false).moetNalaten true = true := by decide

/-- **Geeft de eigenaar het pand in erfpacht terwijl een ander het verhuurde, dan wordt de erfpachter geen verhuurder, maar mag hij de huurder niet hinderen.** De huurder valt dus nooit tussen art. 7:226 en 7:227 in. -/
theorem art7_227_nooitErtussen (r : Recht) (h : art3_8_beperkt r = true) (z o : Bool) (door : Vervreemder) : (Huurhandeling.beperktRecht .erfpacht true).moetNalaten true .ander = true ∧ (Huurhandeling.beperktRecht .erfpacht true true).moetNalaten true .schuldeiserVanVerhuurder = false ∧
    (Huurhandeling.beperktRecht r z o).moetNalaten true door = !(Huurhandeling.beperktRecht r z o).huurGaatOver door := by
  refine ⟨by decide, by decide, by simp [Huurhandeling.moetNalaten, h]⟩

/-! ## Einde door tijd en opzegging (art. 7:228 en 7:230) -/

/-- Hoe lang de huur is aangegaan (art. 7:228). -/
@[artikel "7:228" 1, artikel "7:228" 2]
inductive Huurduur where
  | bepaald (einde : Dag)
  | onbepaald
  deriving DecidableEq, Repr

/-- Een onroerende zaak die geen woonruimte en geen bedrijfsruimte is, zoals een kantoor of een stuk grond (art. 7:228 lid 2 en 7:230a lid 1). -/
@[artikel "7:228" 2]
def Verhuurobject.overigOnroerend : Verhuurobject → Bool
  | v@(.zaak o _ _) => art3_3_onroerend o && !v.woonruimte && !v.bedrijfsruimte
  | _ => false

/-- Een opzegging, met de dagen waarop de huur moet worden betaald. -/
@[artikel "7:228" 2]
structure Huuropzegging where
  op : Dag
  /-- De dag waartegen wordt opgezegd. -/
  tegen : Dag
  betaaldagen : List Dag := []
  deriving DecidableEq, Repr

/-- Art. 7:228 lid 2: is de opzegging van een gewone huur goed? Bij een kantoor of grond tegen een betaaldag en ten minste een maand van tevoren; voor een roerende zaak stelt dit artikel geen termijn. Een opzegging tegen een dag die al voorbij is, werkt niet terug (`Huurduur.gewoonLoopt`). -/
@[artikel "7:228" 2]
def Huuropzegging.gewoonGeldig (z : Huuropzegging) (v : Verhuurobject) : Bool := !v.overigOnroerend || (z.betaaldagen.contains z.tegen && decide (maandenLater z.op 1 ≤ z.tegen))

/-- Art. 7:230: wat de duur wordt als de huurder na afloop met goedvinden van de verhuurder blijft. -/
@[artikel "7:230"]
def Huurduur.naAfloop (d : Huurduur) (blijft goedvinden andereBedoeling : Bool) : Huurduur := if blijft && goedvinden && !andereBedoeling then .onbepaald else d

/-- Art. 7:228 en 7:229 lid 1: loopt een gewone huur op dag `d` nog? Bepaalde tijd loopt vanzelf af, onbepaalde tijd eindigt door opzegging, dus niet eerder dan op de dag van de opzegging zelf. Dat huurder of verhuurder overlijdt (`_overleden`), maakt niets uit. -/
@[artikel "7:228" 1, artikel "7:228" 2, artikel "7:229" 1]
def Huurduur.gewoonLoopt (duur : Huurduur) (v : Verhuurobject) (opzegging : Option Huuropzegging) (d : Dag) (_overleden : Option Dag := none) : Bool := match duur with
  | .bepaald einde => decide (d ≤ einde)
  | .onbepaald => !opzegging.any fun z => z.gewoonGeldig v && decide (max z.op z.tegen ≤ d)

/-- Een kantoor. -/
def voorbeeldKantoor : Verhuurobject := .zaak voorbeeldWoning .anders false

/-- **Een kantoorhuur opzeggen op 1 maart kan pas tegen 1 april**, en niet tegen een dag waarop geen huur wordt betaald. Een gehuurde aanhanger kan morgen terug. -/
theorem art7_228_kantoor : let april := Datum.nr ⟨2026, 4, 1⟩; let dagen := [april, Datum.nr ⟨2026, 5, 1⟩]
    Huuropzegging.gewoonGeldig ⟨Datum.nr ⟨2026, 3, 1⟩, april, dagen⟩ voorbeeldKantoor = true ∧ Huuropzegging.gewoonGeldig ⟨Datum.nr ⟨2026, 3, 2⟩, april, dagen⟩ voorbeeldKantoor = false ∧
    Huuropzegging.gewoonGeldig ⟨Datum.nr ⟨2026, 3, 1⟩, april + 14, dagen⟩ voorbeeldKantoor = false ∧ Huuropzegging.gewoonGeldig ⟨april, april + 1, []⟩ (.zaak {} .anders false) = true := by decide +kernel

/-- **Een huur voor een jaar stopt vanzelf, en vóór die tijd opzeggen helpt niet.** Blijft de huurder met goedvinden zitten, dan loopt zij door tot iemand goed opzegt. De dood van huurder of verhuurder verandert dat niet. -/
theorem art7_230_doorgaan (e d : Dag) (v : Verhuurobject) (z : Option Huuropzegging) (o : Option Dag) (h : e < d) : (Huurduur.bepaald e).gewoonLoopt v z d o = false ∧ (Huurduur.bepaald e).gewoonLoopt v z e o = true ∧
    ((Huurduur.bepaald e).naAfloop true true false).gewoonLoopt v none d o = true ∧ ((Huurduur.bepaald e).naAfloop true true true).gewoonLoopt v none d o = false ∧ ((Huurduur.bepaald e).naAfloop true false false).gewoonLoopt v none d o = false := by
  simp [Huurduur.gewoonLoopt, Huurduur.naAfloop, Nat.not_le.2 h]

/-- **Een kantoorhuur zonder einddatum loopt tot de dag waartegen is opgezegd, en op die dag niet meer.** Een ongeldige opzegging doet niets. Voor een ligplaats geldt de regel van het kantoor niet: dat is woonruimte. -/
theorem art7_228_laatsteDag : let mei := Datum.nr ⟨2026, 5, 1⟩; let z : Huuropzegging := ⟨Datum.nr ⟨2026, 3, 10⟩, mei, [mei]⟩
    Huurduur.onbepaald.gewoonLoopt voorbeeldKantoor (some z) (mei - 1) = true ∧ Huurduur.onbepaald.gewoonLoopt voorbeeldKantoor (some z) mei = false ∧ Huurduur.onbepaald.gewoonLoopt voorbeeldKantoor (some { z with betaaldagen := [] }) mei = true ∧
    Verhuurobject.ligplaats.overigOnroerend = false ∧ Verhuurobject.woonwagen.overigOnroerend = false := by decide +kernel

/-- **Wie de aanhanger op 10 mei opzegt "tegen 1 mei", huurde hem tot 10 mei**: opzeggen met terugwerkende kracht kan niet. -/
theorem art7_228_aanhanger : let mei (d : Nat) := Datum.nr ⟨2026, 5, d⟩; let loopt (tegen d : Nat) := Huurduur.onbepaald.gewoonLoopt (.zaak {} .anders false) (some ⟨mei 10, mei tegen, []⟩) (mei d)
    loopt 1 5 = true ∧ loopt 1 9 = true ∧ loopt 1 10 = false ∧ loopt 12 11 = true ∧ loopt 12 12 = false := by decide +kernel

/-! ## Overlijden van de huurder (art. 7:229) -/

/-- Wat er voor de erfgenamen telt (art. 7:229 lid 2 en 3). -/
@[artikel "7:229" 2, artikel "7:229" 3]
structure Huurdersnalatenschap where
  overleden : Dag
  erfgenamen : Nat
  /-- De echtgenoot of partner erft, en hoe het met de relatie stond. -/
  partnerErft : Bool := false
  relatie : Relatie := .gehuwd
  ervendeKinderen : Nat := 0
  verdelingUitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Is de nalatenschap verdeeld volgens art. 4:13? -/
@[artikel "7:229" 2, artikel "7:229" 3]
def Huurdersnalatenschap.wettelijkVerdeeld (n : Huurdersnalatenschap) : Bool := art4_13_vanToepassing n.partnerErft n.relatie n.ervendeKinderen n.verdelingUitgesloten

/-- Wie na het overlijden opzegt. -/
@[artikel "7:229" 2]
inductive Huurnabestaande where
  | erfgenamen | partner
  deriving DecidableEq, Repr

/-- Art. 7:268, 7:268a lid 1 en 7:232 lid 2: regelt art. 7:268 wat er na het overlijden met de huur gebeurt? Bij woonruimte, behalve bij gebruik van korte duur en bij de ligplaats van een eigen boot. `Samenhang/HuurNaOverlijden.lean` bewijst dat dit hetzelfde is als `art7_268_vanToepassing`. -/
@[artikel "7:229" 2, artikel "7:232" 2, artikel "7:268a" 1]
def Verhuurobject.overlijdenVolgens268 (v : Verhuurobject) (naarAardKort eigenaarVanBoot : Bool) : Bool := v.woonruimte && !naarAardKort && !(v == .ligplaats && eigenaarVanBoot)

/-- Art. 7:229 lid 2 en 7:302: kan deze nabestaande de huur opzeggen? Binnen zes maanden na het overlijden (`termijnEindeMaanden`), en alleen als de erfgenamen de zaak niet aan een ander in gebruik mogen geven. Bij een wettelijke verdeling is het aan de partner.
`termijn`: ten minste zoveel maanden van tevoren: een, of zes bij bedrijfsruimte. `naarAardKort`: gebruik van woonruimte van korte duur, waarvoor art. 7:244 niet geldt (art. 7:232 lid 2).
Waar art. 7:268 geldt, zoals bij een gewone woning, kan het op grond van dit lid niet. Dan zet een medehuurder of huisgenoot de huur voort, of zij eindigt vanzelf aan het eind van de tweede maand, en op verzoek van de erfgenamen een maand eerder (art. 7:268 lid 6, `Huurdersnalatenschap.kanBeeindigen`). Leeskeuze: lid 6 gaat als bijzondere regel voor. Andere lezing: art. 7:268 zet art. 7:229 lid 2 niet met zoveel woorden opzij, dus de erfgenamen kunnen ook met een maand opzeggen zolang de huur nog loopt. `eigenaarVanBoot`: de huurder van een ligplaats was eigenaar van de boot (art. 7:268a).
Bij een kantoor of grond hoeft de dag waartegen wordt opgezegd geen betaaldag te zijn. Leeskeuze: dit lid geeft een eigen recht en noemt alleen een termijn. Andere lezing: ook de eis van art. 7:228 lid 2 geldt, "tegen een voor huurbetaling overeengekomen dag" (`Huuropzegging.gewoonGeldig`). -/
@[artikel "7:229" 2, artikel "7:232" 2, artikel "7:268a" 1]
def Huurdersnalatenschap.magOpzeggen (n : Huurdersnalatenschap) (wie : Huurnabestaande) (i : Ingebruikgeving) (z : Huuropzegging) (termijn : Nat := 1) (naarAardKort : Bool := false) (eigenaarVanBoot : Bool := false) : Bool :=
  !i.object.overlijdenVolgens268 naarAardKort eigenaarVanBoot && !i.bevoegdBij naarAardKort && (if n.wettelijkVerdeeld then wie == .partner else wie == .erfgenamen) && decide (n.overleden ≤ z.op) && decide (z.op ≤ termijnEindeMaanden n.overleden 6) && decide (maandenLater z.op termijn ≤ z.tegen)

/-- Art. 7:229 lid 3: moet de verhuurder eraan meewerken dat de erfgenamen de huur aan een of meer van hen toedelen? -/
@[artikel "7:229" 3]
def Huurdersnalatenschap.toedelingMeewerken (n : Huurdersnalatenschap) (redelijkeBezwaren : Bool) : Bool := decide (2 ≤ n.erfgenamen) && !redelijkeBezwaren && !n.wettelijkVerdeeld

/-- **Laat vader een vrouw en twee kinderen na, dan zegt zij de garage op en niet de kinderen**, en verdelen hoeft de verhuurder niets. Zonder vrouw zeggen de kinderen samen op, of laten zij de garage aan een van hen. Na een half jaar is het te laat. -/
theorem art7_229_garage : let d := Datum.nr ⟨2026, 3, 1⟩; let garage : Ingebruikgeving := { object := voorbeeldKantoor, redelijkeBezwarenVerwacht := true }
    let gezin : Huurdersnalatenschap := { overleden := d, erfgenamen := 3, partnerErft := true, ervendeKinderen := 2 }; let kinderen : Huurdersnalatenschap := { overleden := d, erfgenamen := 2, ervendeKinderen := 2 }
    let z : Huuropzegging := ⟨Datum.nr ⟨2026, 9, 1⟩, Datum.nr ⟨2026, 10, 1⟩, []⟩
    gezin.magOpzeggen .partner garage z = true ∧ gezin.magOpzeggen .erfgenamen garage z = false ∧ kinderen.magOpzeggen .erfgenamen garage z = true ∧ kinderen.magOpzeggen .partner garage z = false ∧
    kinderen.magOpzeggen .erfgenamen garage { z with op := z.op + 1, tegen := z.tegen + 1 } = false ∧ kinderen.magOpzeggen .erfgenamen garage { z with tegen := z.tegen - 1 } = false ∧ kinderen.magOpzeggen .erfgenamen garage { z with op := d - 1 } = false ∧
    kinderen.magOpzeggen .erfgenamen { garage with redelijkeBezwarenVerwacht := false } z = false ∧
    kinderen.toedelingMeewerken false = true ∧ kinderen.toedelingMeewerken true = false ∧ gezin.toedelingMeewerken false = false ∧ Huurdersnalatenschap.toedelingMeewerken { kinderen with erfgenamen := 1 } false = false := by decide +kernel

/-- **De erfgenamen van iemand met een eigen woonboot kunnen de huur van de ligplaats opzeggen, die van een vakantieganger de huur van het huisje meestal niet.** De eersten mogen de ligplaats niet aan een ander geven (art. 7:244), en de huur eindigt ook niet vanzelf (art. 7:268a). De laatsten mogen het vakantiehuis aan een ander geven (art. 7:221), want het verbod van art. 7:244 geldt daar niet (art. 7:232 lid 2). Moesten zij bezwaar van de verhuurder verwachten, dan kunnen zij wel opzeggen. -/
theorem art7_229_vakantiehuis : let d := Datum.nr ⟨2026, 3, 1⟩; let n : Huurdersnalatenschap := { overleden := d, erfgenamen := 2, ervendeKinderen := 2 }; let huis : Ingebruikgeving := { object := .zaak voorbeeldWoning (.wonen ⟨true, false⟩) false }; let z : Huuropzegging := ⟨d, Datum.nr ⟨2026, 4, 1⟩, []⟩
    n.magOpzeggen .erfgenamen { object := .ligplaats } z (eigenaarVanBoot := true) = true ∧ n.magOpzeggen .erfgenamen { object := .ligplaats } z = false ∧ n.magOpzeggen .erfgenamen huis z (naarAardKort := true) = false ∧ n.magOpzeggen .erfgenamen { huis with redelijkeBezwarenVerwacht := true } z (naarAardKort := true) = true := by decide +kernel

/-- **De kinderen van een huurder die alleen woonde, hebben geen half jaar om de huur van de woning op te zeggen** (art. 7:268 lid 6). Overleden op 1 maart 2026: een opzegging van 1 augustus komt te laat, want de huur is op 31 mei al voorbij of van wie er bleef wonen. En tegen 1 april is te vroeg. -/
theorem art7_229_gewoneWoning (wie : Huurnabestaande) (b k : Bool) : let n : Huurdersnalatenschap := { overleden := Datum.nr ⟨2026, 3, 1⟩, erfgenamen := 2, ervendeKinderen := 2 }; let huis : Ingebruikgeving := { object := .zaak voorbeeldWoning (.wonen ⟨true, false⟩) false, redelijkeBezwarenVerwacht := b }
    n.magOpzeggen wie huis ⟨Datum.nr ⟨2026, 8, 1⟩, Datum.nr ⟨2026, 9, 1⟩, []⟩ (eigenaarVanBoot := k) = false ∧ n.magOpzeggen wie huis ⟨Datum.nr ⟨2026, 3, 1⟩, Datum.nr ⟨2026, 4, 1⟩, []⟩ (eigenaarVanBoot := k) = false := by
  cases k <;> exact ⟨rfl, rfl⟩

/-- **Overlijdt de huurder op 28 februari 2026, dan kan tot en met 31 augustus worden opgezegd**: de zes maanden beginnen de dag erna, op 1 maart. -/
theorem art7_229_eindeFebruari : let n : Huurdersnalatenschap := { overleden := Datum.nr ⟨2026, 2, 28⟩, erfgenamen := 2, ervendeKinderen := 2 }; let i : Ingebruikgeving := { object := voorbeeldKantoor, redelijkeBezwarenVerwacht := true }
    n.magOpzeggen .erfgenamen i ⟨Datum.nr ⟨2026, 8, 31⟩, Datum.nr ⟨2026, 9, 30⟩, []⟩ = true ∧ n.magOpzeggen .erfgenamen i ⟨Datum.nr ⟨2026, 9, 1⟩, Datum.nr ⟨2026, 10, 1⟩, []⟩ = false := by decide +kernel

/-! ## Uitstel van ontruiming (art. 7:230a) -/

/-- Hoe de huur eindigde (art. 7:230a lid 2). -/
@[artikel "7:230a" 2]
inductive Huureinde where
  | opgezegdDoorHuurder
  /-- De huurder stemde uitdrukkelijk in met de beëindiging. -/
  | ingestemd
  /-- Veroordeeld tot ontruiming omdat hij zijn verplichtingen niet nakwam. -/
  | veroordeeld
  | anders
  deriving DecidableEq, Repr

/-- Een verzoek om later te mogen ontruimen (art. 7:230a). -/
@[artikel "7:230a" 1, artikel "7:230a" 2, artikel "7:230a" 4, artikel "7:230a" 10]
structure Ontruimingsverzoek where
  object : Verhuurobject := voorbeeldKantoor
  einde : Huureinde := .anders
  /-- Lid 10: het is tegelijk een overeenkomst over gebruik in deeltijd of uitwisseling (art. 7:50a onder c of f). -/
  deeltijdOfUitwisseling : Bool := false
  /-- De dag waartegen schriftelijk ontruiming is aangezegd. -/
  aangezegdTegen : Dag
  /-- Lid 1: de laatste dag van de huur; meestal de dag waartegen ontruiming is aangezegd. -/
  laatsteHuurdag : Dag := aangezegdTegen
  ingediend : Option Dag := none
  /-- De belangen van huurder en onderhuurder worden door ontruiming ernstiger geschaad dan die van de verhuurder door voortzetting. -/
  belangHuurderZwaarder : Bool := false
  /-- De verhuurder maakt aannemelijk dat het door onbehoorlijk gebruik, ernstige overlast of wanbetaling niet van hem te vergen is. -/
  nietTeVergen : Bool := false
  deriving DecidableEq, Repr

/-- Wat de rechter op het verzoek besliste, met de dag waarop (art. 7:230a lid 5 en 7). -/
@[artikel "7:230a" 5, artikel "7:230a" 7]
inductive Ontruimingsbeslissing where
  /-- Lid 5: toegewezen; de termijn is verlengd tot en met dag `tot`. Of dat zo lang mag, zegt `Ontruimingsverzoek.verlengbaarTot`. -/
  | verlengd (op tot : Dag)
  /-- Lid 7: afgewezen. `ontruiming`: het tijdstip dat de rechter vaststelt; op die dag moet de huurder eruit zijn. -/
  | afgewezen (op ontruiming : Dag)
  deriving DecidableEq, Repr

/-- Art. 7:230a lid 3, tweede zin, 5 en 7: hoeft wie op tijd een verzoek deed, op dag `d` nog niet te ontruimen? Niet totdat is beslist, en daarna tot het einde van de verlenging of tot het tijdstip dat de rechter bij afwijzing vaststelt. -/
@[artikel "7:230a" 3, artikel "7:230a" 5, artikel "7:230a" 7]
def uitstelNaVerzoek (beslissing : Option Ontruimingsbeslissing) (d : Dag) : Bool := match beslissing with
  | none => true
  | some (.verlengd op tot) => decide (d < op) || decide (d ≤ tot)
  | some (.afgewezen op ontruiming) => decide (d < op) || decide (d < ontruiming)

/-- Art. 7:230a lid 4: de belangen van huurder en onderhuurder wegen zwaarder, en de verhuurder maakt niet aannemelijk dat het niet van hem te vergen is. Lid 5 zegt dat dit ook voor een volgende verlenging geldt. -/
@[artikel "7:230a" 4, artikel "7:230a" 5]
def art7_230a_lid4 (belangHuurderZwaarder nietTeVergen : Bool) : Bool := belangHuurderZwaarder && !nietTeVergen

namespace Ontruimingsverzoek

/-- Is het gehuurde een gebouw, of een deel daarvan, dat geen woonruimte en geen bedrijfsruimte is? -/
@[artikel "7:230a" 1]
def gebouw (v : Verhuurobject) : Bool := v.overigOnroerend && match v with
  | .zaak o _ _ => o.gebouwOfWerk
  | _ => false

/-- Art. 7:230a lid 1, 2 en 10: beschermt het artikel deze huurder? -/
@[artikel "7:230a" 1, artikel "7:230a" 2, artikel "7:230a" 10]
def beschermd (o : Ontruimingsverzoek) : Bool := gebouw o.object && o.einde == .anders && !o.deeltijdOfUitwisseling

/-- Art. 7:230a lid 1: de laatste dag voor het verzoek, twee maanden "na" de dag waartegen ontruiming is aangezegd. Zij beginnen de dag erna (`termijnEindeMaanden`), net als bij lid 5 en art. 7:229. Andere lezing: van datum tot datum, zoals `AlgemeneTermijnenwet.einddag` telt; aangezegd tegen 28 februari 2027 is de laatste dag dan 28 april en niet 30 april. Wie zeker wil zijn, houdt die vroegere dag aan. Is de laatste dag een zaterdag, zondag of feestdag, dan telt de eerstvolgende gewone dag (Algemene termijnenwet). -/
@[artikel "7:230a" 1]
def uiterlijk (o : Ontruimingsverzoek) : Dag :=
  let laatste := termijnEindeMaanden o.aangezegdTegen 2
  AlgemeneTermijnenwet.art1_2_einddag AlgemeneTermijnenwet.teltMee (laatste - o.aangezegdTegen) (o.aangezegdTegen + 1) laatste

/-- Art. 7:230a lid 1: is het verzoek op tijd gedaan? "Na het einde van de huurovereenkomst" en binnen de twee maanden. Leeskeuze: een verzoek van vóór het einde is te vroeg. Andere lezing: de tweede zin noemt alleen een laatste dag, dus vroeger mag ook. -/
@[artikel "7:230a" 1]
def opTijd (o : Ontruimingsverzoek) : Bool := o.ingediend.any fun i => decide (o.laatsteHuurdag < i) && decide (i ≤ o.uiterlijk)

/-- Art. 7:230a lid 3, 5 en 7: hoeft de huurder op dag `d` nog niet te ontruimen? De eerste twee maanden niet, na een verzoek niet totdat is beslist, en daarna zolang de rechter het zegt. -/
@[artikel "7:230a" 3, artikel "7:230a" 5, artikel "7:230a" 7]
def magNogBlijven (o : Ontruimingsverzoek) (beslissing : Option Ontruimingsbeslissing) (d : Dag) : Bool := o.beschermd && (decide (d ≤ o.uiterlijk) || (o.opTijd && uitstelNaVerzoek beslissing d))

/-- Art. 7:230a lid 4: wijst de rechter het verzoek toe? -/
@[artikel "7:230a" 4]
def toewijsbaar (o : Ontruimingsverzoek) : Bool := o.beschermd && o.opTijd && art7_230a_lid4 o.belangHuurderZwaarder o.nietTeVergen

/-- Art. 7:230a lid 5: mag de rechter de termijn tot en met `tot` verlengen? `eerder`: hoeveel verlengingen er al waren, `vorige`: het einde van de huur of van de vorige verlenging. Telkens hoogstens een jaar, en na de eerste nog tweemaal; dan moet het verzoek er een maand
voor de afloop zijn. Het jaar "na het eindigen" begint de dag erna (`termijnEinde`). -/
@[artikel "7:230a" 5]
def verlengbaarTot (eerder : Nat) (vorige verzocht tot : Dag) : Bool := decide (eerder ≤ 2) && decide (tot ≤ termijnEinde vorige 1) && (eerder == 0 || decide (maandenLater verzocht 1 ≤ vorige))

end Ontruimingsverzoek

/-- Een verzoek om een tweede of derde verlenging (art. 7:230a lid 5). -/
@[artikel "7:230a" 5]
structure Vervolgverlenging where
  /-- Hoeveel verlengingen er al waren. -/
  eerder : Nat := 1
  /-- De laatste dag van de lopende verlenging. -/
  loopt : Dag
  ingediend : Option Dag := none
  belangHuurderZwaarder : Bool := false
  nietTeVergen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:230a lid 5: mag de rechter tot en met `tot` verlengen? Binnen de grenzen van `verlengbaarTot`, en "lid 4" is van toepassing. -/
@[artikel "7:230a" 4, artikel "7:230a" 5]
def Vervolgverlenging.toewijsbaar (v : Vervolgverlenging) (tot : Dag) : Bool := decide (1 ≤ v.eerder) && v.ingediend.any (Ontruimingsverzoek.verlengbaarTot v.eerder v.loopt · tot) && art7_230a_lid4 v.belangHuurderZwaarder v.nietTeVergen

/-- Art. 7:230a lid 5: hoeft de huurder op dag `d` nog niet te ontruimen? Niet tijdens de lopende verlenging, en "lid 3, tweede zin" is van toepassing: een verzoek dat nog kan en op tijd is, schorst totdat is beslist. -/
@[artikel "7:230a" 3, artikel "7:230a" 5]
def Vervolgverlenging.magNogBlijven (v : Vervolgverlenging) (beslissing : Option Ontruimingsbeslissing) (d : Dag) : Bool :=
  decide (d ≤ v.loopt) || (decide (1 ≤ v.eerder) && v.ingediend.any (Ontruimingsverzoek.verlengbaarTot v.eerder v.loopt · v.loopt) && uitstelNaVerzoek beslissing d)

/-- **Een kantoorhuurder heeft vanzelf twee maanden, en daarna alleen als hij erom vroeg.** Zegt hij zelf op, dan niets. Aangezegd tegen 31 maart 2026: 31 mei is een zondag, dus uiterlijk 1 juni. Een stuk grond, een winkel en een woning vallen erbuiten. -/
theorem art7_230a_kantoor : let a := Datum.nr ⟨2026, 3, 31⟩; let o : Ontruimingsverzoek := { aangezegdTegen := a, ingediend := some (Datum.nr ⟨2026, 6, 1⟩), belangHuurderZwaarder := true }; let juli := Datum.nr ⟨2026, 7, 1⟩
    o.toewijsbaar = true ∧ o.magNogBlijven none juli = true ∧ o.magNogBlijven (some (.afgewezen juli juli)) juli = false ∧ Ontruimingsverzoek.toewijsbaar { o with ingediend := some (Datum.nr ⟨2026, 6, 2⟩) } = false ∧
    Ontruimingsverzoek.magNogBlijven { o with ingediend := none } none (Datum.nr ⟨2026, 6, 1⟩) = true ∧ Ontruimingsverzoek.magNogBlijven { o with ingediend := none } none (Datum.nr ⟨2026, 6, 2⟩) = false ∧
    Ontruimingsverzoek.magNogBlijven { o with einde := .opgezegdDoorHuurder } none a = false ∧ Ontruimingsverzoek.toewijsbaar { o with nietTeVergen := true } = false ∧ Ontruimingsverzoek.toewijsbaar { o with belangHuurderZwaarder := false } = false ∧
    Ontruimingsverzoek.toewijsbaar { o with object := .zaak voorbeeldPerceel .anders false } = false ∧ Ontruimingsverzoek.toewijsbaar { o with object := .zaak voorbeeldWoning .kleinhandel true } = false ∧
    Ontruimingsverzoek.toewijsbaar { o with object := .zaak voorbeeldWoning (.wonen ⟨true, false⟩) false } = false ∧ Ontruimingsverzoek.toewijsbaar { o with deeltijdOfUitwisseling := true } = false := by decide +kernel

/-- **Aangezegd tegen 28 februari 2027, dan kan de huurder tot en met 30 april om uitstel vragen**: de twee maanden zijn maart en april. Tegen 30 juni: tot en met 31 augustus. Zo lang blijft hij ook niet onrechtmatig. Wie van datum tot datum telt (de andere lezing), komt op 28 april. -/
theorem art7_230a_eindeMaand : let feb : Ontruimingsverzoek := { aangezegdTegen := Datum.nr ⟨2027, 2, 28⟩, belangHuurderZwaarder := true }; let april := Datum.nr ⟨2027, 4, 30⟩
    feb.uiterlijk = april ∧ { feb with ingediend := some april }.toewijsbaar = true ∧ { feb with ingediend := some (april + 1) }.toewijsbaar = false ∧ feb.magNogBlijven none april = true ∧ feb.magNogBlijven none (april + 1) = false ∧
    { feb with aangezegdTegen := Datum.nr ⟨2027, 6, 30⟩ }.uiterlijk = Datum.nr ⟨2027, 8, 31⟩ ∧
    AlgemeneTermijnenwet.einddag feb.aangezegdTegen (.maanden 2) = some (april - 2) := by decide +kernel

/-- **Krijgt de huurder uitstel, dan mag hij blijven tot en met de dag die de rechter noemt**, en wijst de rechter het af, tot de ontruimingsdag die hij vaststelt. Voor de beslissing mag de huurder sowieso blijven, op de dag van de beslissing zelf niet meer als de verlenging dan al voorbij is (lid 3: "totdat op het verzoek is beslist"). -/
theorem art7_230a_naBeslissing (j : Dag) : let o : Ontruimingsverzoek := { aangezegdTegen := Datum.nr ⟨2026, 3, 31⟩, ingediend := some (Datum.nr ⟨2026, 6, 1⟩), belangHuurderZwaarder := true }; let juli := Datum.nr ⟨2026, 7, 1⟩; let tot := Datum.nr ⟨2027, 3, 31⟩
    o.magNogBlijven (some (.verlengd juli tot)) (juli + 1) = true ∧ o.magNogBlijven (some (.verlengd juli tot)) tot = true ∧ o.magNogBlijven (some (.verlengd juli tot)) (tot + 1) = false ∧
    o.magNogBlijven (some (.afgewezen juli (juli + 14))) (juli + 13) = true ∧ o.magNogBlijven (some (.afgewezen juli (juli + 14))) (juli + 14) = false ∧ uitstelNaVerzoek (some (.verlengd (j + 1) 0)) j = true ∧ uitstelNaVerzoek (some (.afgewezen (j + 1) 0)) j = true ∧ uitstelNaVerzoek (some (.verlengd (j + 1) j)) (j + 1) = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp [uitstelNaVerzoek], by simp [uitstelNaVerzoek], by simp [uitstelNaVerzoek]⟩

/-- **Vraagt de huurder al op nieuwjaarsdag om uitstel terwijl de huur tot en met 31 maart loopt, dan is dat te vroeg** (gekozen lezing). Op 1 april kan het voor het eerst. Loopt de huur langer door dan de dag waartegen ontruiming is aangezegd, dan telt het einde van de huur. -/
theorem art7_230a_teVroeg : let a := Datum.nr ⟨2026, 3, 31⟩; let o (i : Dag) : Ontruimingsverzoek := { aangezegdTegen := a, ingediend := some i, belangHuurderZwaarder := true }
    (o (Datum.nr ⟨2026, 1, 1⟩)).toewijsbaar = false ∧ (o a).toewijsbaar = false ∧ (o (a + 1)).toewijsbaar = true ∧ { o (a + 1) with laatsteHuurdag := a + 1 }.toewijsbaar = false := by decide +kernel

/-- **Ook een tweede verlenging schorst de ontruiming, als zij een maand voor de afloop is gevraagd**, en ook dan moet het belang van de huurder zwaarder wegen. Na de derde verlenging helpt vragen niet meer, en zonder verzoek verlengt de rechter niet. -/
theorem art7_230a_vervolg : let e := Datum.nr ⟨2027, 12, 31⟩; let tot := Datum.nr ⟨2028, 12, 31⟩; let v : Vervolgverlenging := { loopt := e, ingediend := some (Datum.nr ⟨2027, 11, 30⟩), belangHuurderZwaarder := true }
    v.toewijsbaar tot = true ∧ v.toewijsbaar (tot + 1) = false ∧ { v with belangHuurderZwaarder := false }.toewijsbaar tot = false ∧ { v with nietTeVergen := true }.toewijsbaar tot = false ∧ { v with eerder := 3 }.toewijsbaar tot = false ∧ { v with eerder := 0 }.toewijsbaar tot = false ∧
    v.magNogBlijven none (e + 1) = true ∧ { v with ingediend := none }.magNogBlijven none e = true ∧ { v with ingediend := none }.magNogBlijven none (e + 1) = false ∧ { v with ingediend := some (Datum.nr ⟨2027, 12, 1⟩) }.magNogBlijven none (e + 1) = false ∧
    { v with eerder := 3 }.magNogBlijven none (e + 1) = false ∧ { v with eerder := 0 }.magNogBlijven none (e + 1) = false ∧ v.magNogBlijven (some (.afgewezen (e + 5) (e + 9))) (e + 9) = false ∧ v.magNogBlijven (some (.verlengd (e + 5) tot)) tot = true ∧ { v with ingediend := none }.toewijsbaar tot = false := by decide +kernel

/-- **Eindigt de huur op 28 februari 2027, dan kan de rechter verlengen tot en met 29 februari 2028**: het jaar begint op 1 maart. -/
theorem art7_230a_schrikkeldag : let e := Datum.nr ⟨2027, 2, 28⟩; let s := Datum.nr ⟨2028, 2, 29⟩
    Ontruimingsverzoek.verlengbaarTot 0 e e s = true ∧ Ontruimingsverzoek.verlengbaarTot 0 e e (s + 1) = false := by decide +kernel

/-- **Na drie jaar is het echt voorbij**: een eerste verlenging en nog twee, telkens hoogstens een jaar. Wie de tweede te laat vraagt, moet eruit. -/
theorem art7_230a_drieJaar (v z t : Dag) : let e := Datum.nr ⟨2026, 12, 31⟩; let e1 := Datum.nr ⟨2027, 12, 31⟩
    Ontruimingsverzoek.verlengbaarTot 0 e e e1 = true ∧ Ontruimingsverzoek.verlengbaarTot 0 e e (e1 + 1) = false ∧ Ontruimingsverzoek.verlengbaarTot 1 e1 (Datum.nr ⟨2027, 11, 30⟩) (Datum.nr ⟨2028, 12, 31⟩) = true ∧
    Ontruimingsverzoek.verlengbaarTot 1 e1 (Datum.nr ⟨2027, 12, 1⟩) (Datum.nr ⟨2028, 12, 31⟩) = false ∧ Ontruimingsverzoek.verlengbaarTot 2 (Datum.nr ⟨2028, 12, 31⟩) e1 (Datum.nr ⟨2029, 12, 31⟩) = true ∧ Ontruimingsverzoek.verlengbaarTot 3 v z t = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp [Ontruimingsverzoek.verlengbaarTot]⟩

/-- Precies een maand voor de afloop vragen is nog op tijd: afloop 30 december 2027, gevraagd op 30 november. -/
theorem art7_230a_eenMaand : Ontruimingsverzoek.verlengbaarTot 1 (Datum.nr ⟨2027, 12, 30⟩) (Datum.nr ⟨2027, 11, 30⟩) (Datum.nr ⟨2028, 12, 30⟩) = true ∧
    Ontruimingsverzoek.verlengbaarTot 1 (Datum.nr ⟨2027, 12, 29⟩) (Datum.nr ⟨2027, 11, 30⟩) (Datum.nr ⟨2028, 12, 29⟩) = false := by decide +kernel

/-- Hoe de gewezen huurder na het einde van de huur in het pand zit. -/
@[artikel "7:225", artikel "7:230a" 3, artikel "7:230a" 6]
inductive Naverblijf where
  /-- In "de termijn waarmee de verlenging heeft plaats gevonden" (lid 6). -/
  | verlengd
  /-- Hij hoeft nog niet te ontruimen (lid 3), zonder dat de termijn al is verlengd: de eerste twee maanden, en totdat op zijn verzoek is beslist. -/
  | beschermd
  /-- Hij had al weg moeten zijn (art. 7:225). -/
  | onrechtmatig
  deriving DecidableEq, Repr

/-- Art. 7:230a lid 3 en 6: hoe zit hij er op dag `d` na het einde van de huur? Leeskeuze: de verlenging telt vanaf het einde van de twee maanden van lid 1, want die termijn wordt verlengd. Andere lezing: vanaf het einde van de huur, want daaraan meet lid 5 het jaar af.
Deze regel kent alleen het eerste verzoek. Is om een volgende verlenging gevraagd, gebruik dan `Vervolgverlenging.verblijf`. -/
@[artikel "7:225", artikel "7:230a" 3, artikel "7:230a" 6]
def Ontruimingsverzoek.verblijf (o : Ontruimingsverzoek) (beslissing : Option Ontruimingsbeslissing) (d : Dag) : Naverblijf :=
  if !o.magNogBlijven beslissing d then .onrechtmatig else match beslissing with
    | some (.verlengd _ tot) => if o.uiterlijk < d && d ≤ tot then .verlengd else .beschermd
    | _ => .beschermd

/-- Art. 7:230a lid 3, 5 en 6: hetzelfde vanaf de eerste verlenging, als om een volgende is gevraagd. Tijdens de lopende en de nieuwe verlenging `verlengd`; ertussen, zolang het verzoek schorst, `beschermd`. -/
@[artikel "7:225", artikel "7:230a" 3, artikel "7:230a" 5, artikel "7:230a" 6]
def Vervolgverlenging.verblijf (v : Vervolgverlenging) (beslissing : Option Ontruimingsbeslissing) (d : Dag) : Naverblijf :=
  if d ≤ v.loopt then .verlengd else if !v.magNogBlijven beslissing d then .onrechtmatig else match beslissing with
    | some (.verlengd _ tot) => if d ≤ tot then .verlengd else .beschermd
    | _ => .beschermd

/-- Art. 7:230a lid 6 en 7:225: wat de gewezen huurder betaalt voor de tijd na de huur. Is de termijn verlengd, dan wat partijen afspreken, of een redelijk bedrag van de rechter naar het huurpeil ter plaatse. Bleef hij onrechtmatig, dan de vergoeding van art. 7:225.
Hoefde hij nog niet te ontruimen zonder verlenging, dan geldt art. 7:225 niet; zonder afspraak noemen deze artikelen dan geen bedrag (`none`). -/
@[artikel "7:225", artikel "7:230a" 6]
def Naverblijf.vergoeding (v : Naverblijf) (overeengekomen : Option Nat) (redelijk huur schade : Nat) : Option Nat := match v with
  | .verlengd => some (overeengekomen.getD redelijk)
  | .beschermd => overeengekomen
  | .onrechtmatig => some (art7_225_vergoeding true huur schade)

/-- **Wie met toestemming van de rechter blijft, betaalt een redelijke prijs, niet de schade van de verhuurder.** Loopt die een duurdere huurder mis, dan telt dat alleen bij wie onrechtmatig blijft. -/
theorem art7_230a_prijs (h s : Nat) : Naverblijf.verlengd.vergoeding none 1000 h s = some 1000 ∧ Naverblijf.verlengd.vergoeding (some 1200) 1000 h s = some 1200 ∧ Naverblijf.onrechtmatig.vergoeding none 1000 900 5000 = some 5000 ∧ Naverblijf.onrechtmatig.vergoeding none 1000 900 0 = some 900 := ⟨rfl, rfl, rfl, rfl⟩

/-- **Vertrekt de kantoorhuurder zes weken na het einde, dan betaalt hij geen schadevergoeding**: hij hoefde de eerste twee maanden nog niet weg (lid 3), dus hij bleef niet onrechtmatig. Vroeg hij niets, dan is hij dat vanaf 2 juni wel. Beslist de rechter pas na het einde van de verlenging die hij geeft, dan beschermt het verzoek hem tot die beslissing. -/
theorem art7_230a_nietOnrechtmatig : let o : Ontruimingsverzoek := { aangezegdTegen := Datum.nr ⟨2026, 3, 31⟩ }; let mei := Datum.nr ⟨2026, 5, 15⟩; let juni := Datum.nr ⟨2026, 6, 2⟩; let v := { o with ingediend := some mei }; let ja := some (Ontruimingsbeslissing.verlengd (juni + 30) (juni + 90))
    (o.verblijf none mei).vergoeding none 1000 900 5000 = none ∧ (o.verblijf none mei).vergoeding (some 800) 1000 900 5000 = some 800 ∧ (o.verblijf none juni).vergoeding none 1000 900 5000 = some 5000 ∧ v.verblijf none juni = .beschermd ∧
    v.verblijf ja juni = .verlengd ∧ v.verblijf ja (juni - 1) = .beschermd ∧ v.verblijf ja (juni + 90) = .verlengd ∧ v.verblijf ja (juni + 91) = .onrechtmatig ∧
    v.verblijf (some (.verlengd (juni + 90) (juni + 30))) (juni + 60) = .beschermd := by decide +kernel

/-- **Loopt het uitstel tot en met 31 maart 2027 en is op tijd om meer gevraagd, dan zit de huurder er op 15 april niet onrechtmatig**, ook al besliste de rechter nog niet. Vroeg hij niets, of te laat, dan betaalt hij vanaf 1 april de vergoeding van art. 7:225. -/
theorem art7_230a_tweedeVerzoek : let e := Datum.nr ⟨2027, 3, 31⟩; let april := Datum.nr ⟨2027, 4, 15⟩; let v : Vervolgverlenging := { loopt := e, ingediend := some (Datum.nr ⟨2027, 2, 1⟩) }; let ja := some (Ontruimingsbeslissing.verlengd (april + 9) (april + 60))
    v.verblijf none e = .verlengd ∧ v.verblijf none april = .beschermd ∧ (v.verblijf none april).vergoeding none 1000 900 5000 = none ∧ { v with ingediend := none }.verblijf none (e + 1) = .onrechtmatig ∧ { v with ingediend := some (e - 5) }.verblijf none april = .onrechtmatig ∧
    v.verblijf ja april = .verlengd ∧ v.verblijf ja (april + 60) = .verlengd ∧ v.verblijf ja (april + 61) = .onrechtmatig ∧ v.verblijf (some (.verlengd (april + 9) (april - 5))) april = .beschermd ∧
    v.verblijf (some (.afgewezen april (april + 14))) (april + 13) = .beschermd ∧ v.verblijf (some (.afgewezen april (april + 14))) (april + 14) = .onrechtmatig := by decide +kernel

/-- Art. 7:230a lid 6, tweede zin: kan de rechter over het bedrag een voorlopige voorziening treffen? Tijdens een verlenging, als partijen het niet eens zijn en een van hen het verzoekt. -/
@[artikel "7:230a" 6]
def Naverblijf.voorlopigeVoorziening (v : Naverblijf) (overeengekomen : Option Nat) (doorPartijVerzocht : Bool) : Bool := v == .verlengd && overeengekomen.isNone && doorPartijVerzocht

/-- Art. 7:230a lid 6, laatste zin: blijven de rechten en verplichtingen uit de huurovereenkomst verder gewoon gelden? "Gedurende deze termijn", dus tijdens de verlenging. -/
@[artikel "7:230a" 6]
def Naverblijf.huurovereenkomstVanKracht (v : Naverblijf) : Bool := v == .verlengd

/-- Met welk recht hij de zaak onder zich heeft: zolang hij niet hoeft te ontruimen, zoals een huurder. -/
@[artikel "7:230a" 3, artikel "7:230a" 6]
def Naverblijf.titel (v : Naverblijf) : Houdtitel := huurderstitel (v == .onrechtmatig)

/-- **Tijdens de verlenging blijft het contract gelden, ook de plicht om een goed huurder te zijn**; in de eerste twee maanden zegt de wet dat niet, maar opeisen kan de eigenaar het pand ook dan niet (art. 5:2). Over de prijs kan de rechter alvast iets bepalen, als iemand het vraagt en er geen afspraak is. -/
theorem art7_230a_lid6_vanKracht (v : Naverblijf) (p : Nat) : Naverblijf.verlengd.huurovereenkomstVanKracht = true ∧ Naverblijf.beschermd.huurovereenkomstVanKracht = false ∧ Naverblijf.onrechtmatig.huurovereenkomstVanKracht = false ∧ art5_2_kanOpeisen true v.titel = (v == .onrechtmatig) ∧
    Naverblijf.verlengd.voorlopigeVoorziening none true = true ∧ Naverblijf.verlengd.voorlopigeVoorziening none false = false ∧ Naverblijf.verlengd.voorlopigeVoorziening (some p) true = false ∧ Naverblijf.beschermd.voorlopigeVoorziening none true = false := by
  cases v <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Beslissingen van de rechter -/

/-- Beslissingen over het einde van de huur, met wat titel 4 over hun kracht zegt. -/
@[artikel "7:230a" 7, artikel "7:230a" 8]
inductive Huurbeslissing where
  /-- Art. 7:230a lid 4 en 5: later ontruimen. -/
  | uitstel
  /-- Art. 7:230a lid 7: het verzoek is afgewezen. -/
  | uitstelGeweigerd
  /-- Art. 7:262: het geschil na een uitspraak van de huurcommissie. -/
  | naHuurcommissie
  /-- Art. 7:273 lid 2: de vordering is afgewezen en de huur van de woonruimte verlengd. -/
  | woonhuurVerlengd
  /-- Art. 7:273 lid 3: de huur van de woonruimte eindigt. -/
  | woonhuurEindigt
  /-- Art. 7:296 lid 5: de huur van de bedrijfsruimte eindigt. -/
  | bedrijfshuurEindigt
  /-- Art. 7:301 lid 4: afwijkende bedingen zijn niet goedgekeurd en op verzoek van de verhuurder eindigt de korte huur. -/
  | korteHuurEindigt
  deriving DecidableEq, Repr

/-- Geldt de beslissing als een veroordeling tot ontruiming, tegen de dag die de rechter vaststelt? -/
@[artikel "7:230a" 7, artikel "7:273" 3, artikel "7:296" 5, artikel "7:301" 4]
def Huurbeslissing.ontruimingstitel : Huurbeslissing → Bool
  | .uitstelGeweigerd | .woonhuurEindigt | .bedrijfshuurEindigt | .korteHuurEindigt => true
  | .uitstel | .woonhuurVerlengd | .naHuurcommissie => false

/-- Art. 7:230a lid 5 en 7: wat voor beslissing het op een verzoek om uitstel is. Bij afwijzing is het tijdstip van ontruiming dat de rechter vaststelt, ook de dag waartegen de veroordeling geldt. -/
@[artikel "7:230a" 5, artikel "7:230a" 7]
def Ontruimingsbeslissing.soort : Ontruimingsbeslissing → Huurbeslissing
  | .verlengd .. => .uitstel
  | .afgewezen .. => .uitstelGeweigerd

/-- **Wijst de rechter het uitstel af, dan kan de verhuurder ontruimen vanaf de dag die de rechter noemt, zonder tweede proces**; de dag ervoor mag de huurder nog blijven. -/
theorem art7_230a_lid7_tijdstip (op dag tot : Dag) (h : op ≤ dag) : (Ontruimingsbeslissing.afgewezen op (dag + 1)).soort.ontruimingstitel = true ∧ (Ontruimingsbeslissing.verlengd op tot).soort.ontruimingstitel = false ∧
    uitstelNaVerzoek (some (.afgewezen op (dag + 1))) dag = true ∧ uitstelNaVerzoek (some (.afgewezen op (dag + 1))) (dag + 1) = false := by
  refine ⟨rfl, rfl, by simp [uitstelNaVerzoek], by simp [uitstelNaVerzoek, Nat.not_lt.2 (Nat.le_succ_of_le h)]⟩

/-- Staat er hoger beroep of cassatie open? Niet bij art. 7:230a en 7:262. -/
@[artikel "7:230a" 8, artikel "7:262" 2]
def Huurbeslissing.hogereVoorziening : Huurbeslissing → Bool
  | .uitstel | .uitstelGeweigerd | .naHuurcommissie => false
  | _ => true

/-- **De kantoorhuurder krijgt één kans, de bewoner en de winkelier kunnen in beroep.** Verliezen zij, dan is geen tweede proces nodig om hen eruit te zetten. -/
theorem ontruimingstitel_eenKans : Huurbeslissing.uitstelGeweigerd.hogereVoorziening = false ∧ Huurbeslissing.woonhuurEindigt.hogereVoorziening = true ∧ Huurbeslissing.bedrijfshuurEindigt.hogereVoorziening = true ∧ Huurbeslissing.naHuurcommissie.hogereVoorziening = false ∧
    Huurbeslissing.uitstel.hogereVoorziening = false ∧
    Huurbeslissing.uitstelGeweigerd.ontruimingstitel = true ∧ Huurbeslissing.woonhuurEindigt.ontruimingstitel = true ∧ Huurbeslissing.bedrijfshuurEindigt.ontruimingstitel = true ∧ Huurbeslissing.korteHuurEindigt.ontruimingstitel = true ∧ Huurbeslissing.woonhuurVerlengd.ontruimingstitel = false := by decide

/-! ## Ontbinding (art. 7:231) -/

/-- Waarom het gehuurde door de overheid is gesloten (art. 7:231 lid 2). -/
@[artikel "7:231" 2]
inductive Overheidssluiting where
  /-- Art. 174a Gemeentewet. `gedragingen`: door gedragingen in of vlak bij het gehuurde is de openbare orde ernstig verstoord, of dat wordt ernstig gevreesd. -/
  | art174a (b : Gemeentewet.Art174a_Besluit) (gedragingen : Bool)
  /-- Een verordening van art. 174 Gemeentewet, met dezelfde gedragingen. `vanaf`: de eerste dag van de sluiting; `tot`: de eerste dag waarop het pand weer open mag, `none` bij onbepaalde tijd. -/
  | verordening (gedragingen : Bool) (vanaf : Dag) (tot : Option Dag := none)
  /-- Art. 13b Opiumwet. `gehandeld`: in het gebouw is in strijd met art. 2, 2a, 3, 10a, 10c of 11a Opiumwet gehandeld. -/
  | opiumwet (b : Opiumwet.Sluitingsbesluit) (gehandeld : Bool)
  /-- Art. 17 Woningwet, na herhaalde overtreding met gevaar of een bedreigde leefbaarheid; `vanaf` en `tot` zoals hierboven. -/
  | woningwet (vanaf : Dag) (tot : Option Dag := none)
  deriving DecidableEq, Repr

/-- Art. 7:231 lid 2: mag de verhuurder op dag `d` met een brief ontbinden (art. 6:267)? Het pand moet dan op die grond gesloten zijn. Leeskeuze: "is gesloten" betekent dat het die dag nog dicht is, bij elke grond. Andere lezing: na de heropening kan hij ook nog ontbinden. -/
@[artikel "7:231" 2]
def Overheidssluiting.magOntbinden (s : Overheidssluiting) (d : Dag) : Bool := match s with
  | .art174a b gedragingen => gedragingen && b.geslotenOp d
  | .verordening gedragingen vanaf tot => gedragingen && decide (vanaf ≤ d) && tot.all (d < ·)
  | .opiumwet b gehandeld => gehandeld && b.geslotenOp d
  | .woningwet vanaf tot => decide (vanaf ≤ d) && tot.all (d < ·)

vereist Woningwet art "17" voor Overheidssluiting.magOntbinden omdat "burgemeester en wethouders sluiten het gebouw na herhaalde overtreding"

/-- Waarop een ontbinding steunt (art. 7:231 lid 1 en 2 en 7:210). -/
@[artikel "7:231" 1, artikel "7:231" 2]
inductive Huurontbindingsgrond where
  /-- De huurder schoot tekort. -/
  | tekortHuurder
  | sluiting (s : Overheidssluiting)
  /-- Art. 7:210: er is geen genot meer en het gebrek hoeft niet te worden verholpen. -/
  | geenGenot (g : Huurgebrek)
  deriving DecidableEq, Repr

/-- Een gebouw, een woonwagen, een standplaats of een ligplaats (art. 7:226 lid 4 en 7:231 lid 1). -/
@[artikel "7:226" 4, artikel "7:231" 1]
def Verhuurobject.gebouwOfWoonplek : Verhuurobject → Bool
  | .zaak o _ _ => art3_3_onroerend o && o.gebouwOfWerk
  | _ => true

/-- Art. 7:231: kan de verhuurder op dag `d` buiten de rechter om ontbinden? Bij een gebouw of woonplek niet wegens tekortschieten; daarbuiten wel. -/
@[artikel "7:231" 1, artikel "7:231" 2]
def Huurontbindingsgrond.zonderRechter (g : Huurontbindingsgrond) (v : Verhuurobject) (d : Dag) : Bool := match g with
  | .tekortHuurder => !v.gebouwOfWoonplek
  | .sluiting s => s.magOntbinden d
  | .geenGenot gebrek => gebrek.beidenOntbinden true

/-- **Een huurder die niet betaalt, zet je niet met een brief uit huis; een hennepkweker na een sluiting wel.** Zonder sluiting niet, ook al staat de kwekerij er. Een leaseauto kan de verhuurder zonder rechter terughalen. -/
theorem art7_231_brief (d : Dag) (w : Bestemming) (l : Bool) : let besluit : Opiumwet.Sluitingsbesluit := { feiten := { pand := .woning, voorbereiding := some .art11a }, vanaf := d }
    Huurontbindingsgrond.tekortHuurder.zonderRechter (.zaak voorbeeldWoning w l) d = false ∧ Huurontbindingsgrond.tekortHuurder.zonderRechter .ligplaats d = false ∧ Huurontbindingsgrond.tekortHuurder.zonderRechter (.zaak {} w l) d = true ∧
    (Huurontbindingsgrond.sluiting (.opiumwet besluit true)).zonderRechter .woonwagen d = true ∧ (Huurontbindingsgrond.sluiting (.opiumwet { besluit with vanaf := d + 1 } true)).zonderRechter .woonwagen d = false ∧
    (Huurontbindingsgrond.sluiting (.opiumwet besluit false)).zonderRechter .woonwagen d = false ∧ (Huurontbindingsgrond.sluiting (.woningwet (d + 1))).zonderRechter .woonwagen d = false ∧ (Huurontbindingsgrond.sluiting (.verordening false d)).zonderRechter .woonwagen d = false ∧
    (Huurontbindingsgrond.geenGenot {}).zonderRechter .woonwagen d = false ∧ (Huurontbindingsgrond.geenGenot { onmogelijk := true }).zonderRechter .woonwagen d = true := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, ?_, rfl, rfl, rfl⟩
  · simp [Huurontbindingsgrond.zonderRechter, Overheidssluiting.magOntbinden, Opiumwet.Sluitingsbesluit.geslotenOp]
  · simp [Huurontbindingsgrond.zonderRechter, Overheidssluiting.magOntbinden, Opiumwet.Sluitingsbesluit.geslotenOp]
  · simp [Huurontbindingsgrond.zonderRechter, Overheidssluiting.magOntbinden]

/-- **Een woning die is gesloten omdat er een wapen lag, is niet genoeg als de huurder of zijn bezoek niets deed**, en een sluiting zonder geldige grond ook niet. -/
theorem art7_231_wapen (v : Verhuurobject) (d : Dag) (g : Bool) : let b (grond : Gemeentewet.Art174a_Grond) : Gemeentewet.Art174a_Besluit := ⟨.woning, grond, d, d + 30⟩
    (Huurontbindingsgrond.sluiting (.art174a (b (.lid1 .wapen .ernstigeVreesVoorVerstoring)) false)).zonderRechter v d = false ∧ (Huurontbindingsgrond.sluiting (.art174a (b (.lid1 .wapen .ernstigeVreesVoorVerstoring)) true)).zonderRechter v d = true ∧
    (Huurontbindingsgrond.sluiting (.art174a (b (.lid1 .gedragingen .ernstigeVreesVoorVerstoring)) g)).zonderRechter v d = false ∧ (Huurontbindingsgrond.sluiting (.art174a (b (.lid1 .wapen .ernstigeVreesVoorVerstoring)) true)).zonderRechter v (d + 30) = false := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;>
    simp [Huurontbindingsgrond.zonderRechter, Overheidssluiting.magOntbinden, Gemeentewet.Art174a_Besluit.geslotenOp, Gemeentewet.Art174a_Besluit.rechtmatig, Gemeentewet.Art174a_Grond.draagt, Gemeentewet.art174a_lid1_grond]

/-- **Vanaf de eerste dag van de sluiting kan de verhuurder ontbinden**, ook na een sluiting door de gemeente op grond van de Woningwet of een verordening. -/
theorem art7_231_eersteDag (d : Dag) : (Overheidssluiting.woningwet d).magOntbinden d = true ∧ (Overheidssluiting.verordening true d).magOntbinden d = true ∧ (Overheidssluiting.verordening true (d + 1)).magOntbinden d = false := by
  simp [Overheidssluiting.magOntbinden, Nat.not_succ_le_self]

/-- **Mag het pand weer open, dan kan de verhuurder niet meer met een brief ontbinden**, op welke grond het ook dicht was (gekozen lezing). De dag ervoor nog wel. -/
theorem art7_231_weerOpen (d : Dag) : (Overheidssluiting.verordening true d (some (d + 1))).magOntbinden d = true ∧ (Overheidssluiting.verordening true d (some (d + 1))).magOntbinden (d + 1) = false ∧
    (Overheidssluiting.woningwet d (some (d + 1))).magOntbinden d = true ∧ (Overheidssluiting.woningwet d (some (d + 1))).magOntbinden (d + 1) = false := by simp [Overheidssluiting.magOntbinden]

/-- **De kinderen van een overleden kantoorhuurder kunnen op 10 maart opzeggen tegen 10 april**, ook als de huur op de eerste van de maand wordt betaald (gekozen lezing). De huurder zelf had dat niet gekund (art. 7:228 lid 2). -/
theorem art7_229_betaaldag : let n : Huurdersnalatenschap := { overleden := Datum.nr ⟨2026, 3, 1⟩, erfgenamen := 2, ervendeKinderen := 2 }; let z : Huuropzegging := ⟨Datum.nr ⟨2026, 3, 10⟩, Datum.nr ⟨2026, 4, 10⟩, [Datum.nr ⟨2026, 4, 1⟩, Datum.nr ⟨2026, 5, 1⟩]⟩
    n.magOpzeggen .erfgenamen { object := voorbeeldKantoor, redelijkeBezwarenVerwacht := true } z = true ∧ z.gewoonGeldig voorbeeldKantoor = false := by decide +kernel

/-- De nabestaanden kunnen op de dag van het overlijden al opzeggen. -/
theorem art7_229_zelfdeDag : let d := Datum.nr ⟨2026, 3, 1⟩; let n : Huurdersnalatenschap := { overleden := d, erfgenamen := 2, ervendeKinderen := 2 }
    n.magOpzeggen .erfgenamen { object := voorbeeldKantoor, redelijkeBezwarenVerwacht := true } ⟨d, Datum.nr ⟨2026, 4, 1⟩, []⟩ = true := by decide +kernel

/-- Een nieuwe eigenaar is geen houder van een beperkt recht; voor hem geldt art. 7:226 en niet 7:227. En de huur van een kale akker of parkeerplaats kan wel zonder rechter worden ontbonden. -/
theorem art7_227_eigenaar (b : Bool) (d : Dag) : Huurhandeling.overdracht.moetNalaten b = false ∧ Huurontbindingsgrond.tekortHuurder.zonderRechter (.zaak voorbeeldPerceel .anders false) d = true := ⟨rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
