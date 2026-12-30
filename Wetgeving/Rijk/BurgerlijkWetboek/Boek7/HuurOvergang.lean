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
  /-- Vestiging of overdracht van een beperkt recht. `zelfstandig`: het hangt niet aan een ander recht (art. 3:7). -/
  | beperktRecht (r : Recht) (zelfstandig : Bool)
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

/-- Art. 7:226 lid 1 en 2: gaat de huur over op de verkrijger? Bij overdracht en bij een zelfstandig vruchtgebruik, erfpacht of opstal. Lid 2 stelt alleen de overdracht door een schuldeiser gelijk. -/
@[artikel "7:226" 1, artikel "7:226" 2]
def Huurhandeling.huurGaatOver (h : Huurhandeling) (door : Vervreemder) : Bool := match h, door with
  | .overdracht, .verhuurder | .overdracht, .schuldeiserVanVerhuurder => true
  | .beperktRecht r zelfstandig, .verhuurder => zelfstandig && (r == .vruchtgebruik || r == .erfpacht || r == .opstal)
  | _, _ => false

/-- Een verplichting uit de huur (art. 7:226 lid 1 en 3). -/
@[artikel "7:226" 1, artikel "7:226" 3]
structure Huurverplichting where
  opeisbaar : Dag
  /-- Het beding houdt onmiddellijk verband met het gebruik van de zaak tegen de tegenprestatie. -/
  onmiddellijkVerband : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:226 lid 1 en 3: gaat dit recht of deze verplichting mee naar de verkrijger? Alleen wat na de overgang opeisbaar wordt. -/
@[artikel "7:226" 1, artikel "7:226" 3]
def Huurverplichting.voorVerkrijger (v : Huurverplichting) (overgang : Dag) : Bool := decide (overgang < v.opeisbaar) && v.onmiddellijkVerband

/-- **Koop breekt geen huur, ook niet als de bank het huis verkoopt.** Een hypotheek of een recht van overpad maakt niemand verhuurder, en verkoop door een eigenaar die zelf niet verhuurde ook niet. -/
theorem art7_226_koopBreektGeenHuur (z : Bool) (r : Recht) : Huurhandeling.overdracht.huurGaatOver .verhuurder = true ∧ Huurhandeling.overdracht.huurGaatOver .schuldeiserVanVerhuurder = true ∧
    (Huurhandeling.beperktRecht .erfpacht true).huurGaatOver .verhuurder = true ∧ (Huurhandeling.beperktRecht .opstal false).huurGaatOver .verhuurder = false ∧ (Huurhandeling.beperktRecht .hypotheek z).huurGaatOver .verhuurder = false ∧
    (Huurhandeling.beperktRecht .erfdienstbaarheid z).huurGaatOver .verhuurder = false ∧ Huurhandeling.overdracht.huurGaatOver .ander = false ∧ (Huurhandeling.beperktRecht r z).huurGaatOver .schuldeiserVanVerhuurder = false := by
  cases z <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **De huurachterstand van vóór de verkoop blijft bij de oude eigenaar, de huur van daarna is voor de nieuwe.** Een afspraak over iets anders, zoals een koopoptie, bindt de nieuwe eigenaar niet vanzelf. -/
theorem art7_226_achterstand (o : Dag) : ({ opeisbaar := o } : Huurverplichting).voorVerkrijger o = false ∧ ({ opeisbaar := o + 1 } : Huurverplichting).voorVerkrijger o = true ∧
    ({ opeisbaar := o + 1, onmiddellijkVerband := false } : Huurverplichting).voorVerkrijger o = false := by simp [Huurverplichting.voorVerkrijger]

/-- Art. 7:227: moet de houder van een beperkt recht dat niet onder art. 7:226 valt, een gebruik nalaten dat de huurder hindert? -/
@[artikel "7:227"]
def Huurhandeling.moetNalaten (h : Huurhandeling) (belemmertHuurder : Bool) : Bool := match h with
  | .beperktRecht r _ => art3_8_beperkt r && !h.huurGaatOver .verhuurder && belemmertHuurder
  | .overdracht => false

/-- **De buurman met een nieuw recht van overpad moet om de huurder heen lopen.** Een nieuwe erfpachter hoeft dat niet uit te stellen: hij is zelf verhuurder geworden. -/
theorem art7_227_overpad : (Huurhandeling.beperktRecht .erfdienstbaarheid false).moetNalaten true = true ∧ (Huurhandeling.beperktRecht .erfdienstbaarheid false).moetNalaten false = false ∧
    (Huurhandeling.beperktRecht .erfpacht true).moetNalaten true = false ∧ (Huurhandeling.beperktRecht .opstal false).moetNalaten true = true := by decide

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

/-- Art. 7:228 lid 2: is de opzegging van een gewone huur goed? Bij een kantoor of grond tegen een betaaldag en ten minste een maand van tevoren; voor een roerende zaak stelt dit artikel geen termijn. -/
@[artikel "7:228" 2]
def Huuropzegging.gewoonGeldig (z : Huuropzegging) (v : Verhuurobject) : Bool := !v.overigOnroerend || (z.betaaldagen.contains z.tegen && decide (maandenLater z.op 1 ≤ z.tegen))

/-- Art. 7:230: wat de duur wordt als de huurder na afloop met goedvinden van de verhuurder blijft. -/
@[artikel "7:230"]
def Huurduur.naAfloop (d : Huurduur) (blijft goedvinden andereBedoeling : Bool) : Huurduur := if blijft && goedvinden && !andereBedoeling then .onbepaald else d

/-- Art. 7:228 en 7:229 lid 1: loopt een gewone huur op dag `d` nog? Bepaalde tijd loopt vanzelf af, onbepaalde tijd eindigt door opzegging. Dat huurder of verhuurder overlijdt (`_overleden`), maakt niets uit. -/
@[artikel "7:228" 1, artikel "7:228" 2, artikel "7:229" 1]
def Huurduur.gewoonLoopt (duur : Huurduur) (v : Verhuurobject) (opzegging : Option Huuropzegging) (d : Dag) (_overleden : Option Dag := none) : Bool := match duur with
  | .bepaald einde => decide (d ≤ einde)
  | .onbepaald => !opzegging.any fun z => z.gewoonGeldig v && decide (z.tegen ≤ d)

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

/-- Art. 7:229 lid 2 en 7:302: kan deze nabestaande de huur opzeggen? Binnen zes maanden na het overlijden, en alleen als de erfgenamen de zaak niet aan een ander in gebruik mogen geven. Bij een wettelijke verdeling is het aan de partner.
`termijn`: ten minste zoveel maanden van tevoren: een, of zes bij bedrijfsruimte. -/
@[artikel "7:229" 2]
def Huurdersnalatenschap.magOpzeggen (n : Huurdersnalatenschap) (wie : Huurnabestaande) (i : Ingebruikgeving) (z : Huuropzegging) (termijn : Nat := 1) : Bool :=
  !i.bevoegd && (if n.wettelijkVerdeeld then wie == .partner else wie == .erfgenamen) && decide (n.overleden ≤ z.op) && decide (z.op ≤ maandenLater n.overleden 6) && decide (maandenLater z.op termijn ≤ z.tegen)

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
  ingediend : Option Dag := none
  /-- De belangen van huurder en onderhuurder worden door ontruiming ernstiger geschaad dan die van de verhuurder door voortzetting. -/
  belangHuurderZwaarder : Bool := false
  /-- De verhuurder maakt aannemelijk dat het door onbehoorlijk gebruik, ernstige overlast of wanbetaling niet van hem te vergen is. -/
  nietTeVergen : Bool := false
  deriving DecidableEq, Repr

namespace Ontruimingsverzoek

/-- Is het gehuurde een gebouw, of een deel daarvan, dat geen woonruimte en geen bedrijfsruimte is? -/
@[artikel "7:230a" 1]
def gebouw (v : Verhuurobject) : Bool := v.overigOnroerend && match v with
  | .zaak o _ _ => o.gebouwOfWerk
  | _ => false

/-- Art. 7:230a lid 1, 2 en 10: beschermt het artikel deze huurder? -/
@[artikel "7:230a" 1, artikel "7:230a" 2, artikel "7:230a" 10]
def beschermd (o : Ontruimingsverzoek) : Bool := gebouw o.object && o.einde == .anders && !o.deeltijdOfUitwisseling

/-- Art. 7:230a lid 1: de laatste dag voor het verzoek, twee maanden na de dag waartegen ontruiming is aangezegd. -/
@[artikel "7:230a" 1]
def uiterlijk (o : Ontruimingsverzoek) : Dag := huurtermijnEinde o.aangezegdTegen (.maanden 2)

@[artikel "7:230a" 1]
def opTijd (o : Ontruimingsverzoek) : Bool := o.ingediend.any (· ≤ o.uiterlijk)

/-- Art. 7:230a lid 3: hoeft de huurder op dag `d` nog niet te ontruimen? De eerste twee maanden niet, en na een verzoek niet totdat is beslist. -/
@[artikel "7:230a" 3]
def magNogBlijven (o : Ontruimingsverzoek) (beslist : Option Dag) (d : Dag) : Bool := o.beschermd && (decide (d ≤ o.uiterlijk) || (o.opTijd && beslist.all (d < ·)))

/-- Art. 7:230a lid 4: wijst de rechter het verzoek toe? -/
@[artikel "7:230a" 4]
def toewijsbaar (o : Ontruimingsverzoek) : Bool := o.beschermd && o.opTijd && o.belangHuurderZwaarder && !o.nietTeVergen

/-- Art. 7:230a lid 5: mag de rechter de termijn tot en met `tot` verlengen? `eerder`: hoeveel verlengingen er al waren, `vorige`: het einde van de huur of van de vorige verlenging. Telkens hoogstens een jaar, en na de eerste nog tweemaal; dan moet het verzoek er een maand
voor de afloop zijn. -/
@[artikel "7:230a" 5]
def verlengbaarTot (eerder : Nat) (vorige verzocht tot : Dag) : Bool := decide (eerder ≤ 2) && decide (tot ≤ jarenLater vorige 1) && (eerder == 0 || decide (maandenLater verzocht 1 ≤ vorige))

end Ontruimingsverzoek

/-- **Een kantoorhuurder heeft vanzelf twee maanden, en daarna alleen als hij erom vroeg.** Zegt hij zelf op, dan niets. Aangezegd tegen 31 maart 2026: 31 mei is een zondag, dus uiterlijk 1 juni. Een stuk grond, een winkel en een woning vallen erbuiten. -/
theorem art7_230a_kantoor : let a := Datum.nr ⟨2026, 3, 31⟩; let o : Ontruimingsverzoek := { aangezegdTegen := a, ingediend := some (Datum.nr ⟨2026, 6, 1⟩), belangHuurderZwaarder := true }; let juli := Datum.nr ⟨2026, 7, 1⟩
    o.toewijsbaar = true ∧ o.magNogBlijven none juli = true ∧ o.magNogBlijven (some juli) juli = false ∧ Ontruimingsverzoek.toewijsbaar { o with ingediend := some (Datum.nr ⟨2026, 6, 2⟩) } = false ∧
    Ontruimingsverzoek.magNogBlijven { o with ingediend := none } none (Datum.nr ⟨2026, 6, 1⟩) = true ∧ Ontruimingsverzoek.magNogBlijven { o with ingediend := none } none (Datum.nr ⟨2026, 6, 2⟩) = false ∧
    Ontruimingsverzoek.magNogBlijven { o with einde := .opgezegdDoorHuurder } none a = false ∧ Ontruimingsverzoek.toewijsbaar { o with nietTeVergen := true } = false ∧ Ontruimingsverzoek.toewijsbaar { o with belangHuurderZwaarder := false } = false ∧
    Ontruimingsverzoek.toewijsbaar { o with object := .zaak voorbeeldPerceel .anders false } = false ∧ Ontruimingsverzoek.toewijsbaar { o with object := .zaak voorbeeldWoning .kleinhandel true } = false ∧
    Ontruimingsverzoek.toewijsbaar { o with object := .zaak voorbeeldWoning (.wonen ⟨true, false⟩) false } = false ∧ Ontruimingsverzoek.toewijsbaar { o with deeltijdOfUitwisseling := true } = false := by decide +kernel

/-- **Na drie jaar is het echt voorbij**: een eerste verlenging en nog twee, telkens hoogstens een jaar. Wie de tweede te laat vraagt, moet eruit. -/
theorem art7_230a_drieJaar (v z t : Dag) : let e := Datum.nr ⟨2026, 12, 31⟩; let e1 := Datum.nr ⟨2027, 12, 31⟩
    Ontruimingsverzoek.verlengbaarTot 0 e e e1 = true ∧ Ontruimingsverzoek.verlengbaarTot 0 e e (e1 + 1) = false ∧ Ontruimingsverzoek.verlengbaarTot 1 e1 (Datum.nr ⟨2027, 11, 30⟩) (Datum.nr ⟨2028, 12, 31⟩) = true ∧
    Ontruimingsverzoek.verlengbaarTot 1 e1 (Datum.nr ⟨2027, 12, 1⟩) (Datum.nr ⟨2028, 12, 31⟩) = false ∧ Ontruimingsverzoek.verlengbaarTot 2 (Datum.nr ⟨2028, 12, 31⟩) e1 (Datum.nr ⟨2029, 12, 31⟩) = true ∧ Ontruimingsverzoek.verlengbaarTot 3 v z t = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp [Ontruimingsverzoek.verlengbaarTot]⟩

/-- Precies een maand voor de afloop vragen is nog op tijd: afloop 30 december 2027, gevraagd op 30 november. -/
theorem art7_230a_eenMaand : Ontruimingsverzoek.verlengbaarTot 1 (Datum.nr ⟨2027, 12, 30⟩) (Datum.nr ⟨2027, 11, 30⟩) (Datum.nr ⟨2028, 12, 30⟩) = true ∧
    Ontruimingsverzoek.verlengbaarTot 1 (Datum.nr ⟨2027, 12, 29⟩) (Datum.nr ⟨2027, 11, 30⟩) (Datum.nr ⟨2028, 12, 29⟩) = false := by decide +kernel

/-- Art. 7:230a lid 6 en 7:225: wat de gewezen huurder betaalt voor de tijd na de huur. Is de termijn verlengd, dan wat partijen afspreken, of een redelijk bedrag van de rechter naar het huurpeil ter plaatse; anders is hij onrechtmatig gebleven. -/
@[artikel "7:230a" 6]
def vergoedingNaEinde (verlengd : Bool) (overeengekomen : Option Nat) (redelijk huur schade : Nat) : Nat := if verlengd then overeengekomen.getD redelijk else art7_225_vergoeding true huur schade

/-- **Wie met toestemming van de rechter blijft, betaalt een redelijke prijs, niet de schade van de verhuurder.** Loopt die een duurdere huurder mis, dan telt dat alleen bij wie onrechtmatig blijft. -/
theorem art7_230a_prijs : vergoedingNaEinde true none 1000 900 5000 = 1000 ∧ vergoedingNaEinde true (some 1200) 1000 900 5000 = 1200 ∧ vergoedingNaEinde false none 1000 900 5000 = 5000 ∧ vergoedingNaEinde false none 1000 900 0 = 900 := by decide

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
  /-- Een verordening van art. 174 Gemeentewet, met dezelfde gedragingen. `vanaf`: de eerste dag van de sluiting. -/
  | verordening (gedragingen : Bool) (vanaf : Dag)
  /-- Art. 13b Opiumwet. `gehandeld`: in het gebouw is in strijd met art. 2, 2a, 3, 10a, 10c of 11a Opiumwet gehandeld. -/
  | opiumwet (b : Opiumwet.Sluitingsbesluit) (gehandeld : Bool)
  /-- Art. 17 Woningwet, na herhaalde overtreding met gevaar of een bedreigde leefbaarheid. -/
  | woningwet (vanaf : Dag)
  deriving DecidableEq, Repr

/-- Art. 7:231 lid 2: mag de verhuurder op dag `d` met een brief ontbinden (art. 6:267)? Het pand moet dan op die grond gesloten zijn. -/
@[artikel "7:231" 2]
def Overheidssluiting.magOntbinden (s : Overheidssluiting) (d : Dag) : Bool := match s with
  | .art174a b gedragingen => gedragingen && b.geslotenOp d
  | .verordening gedragingen vanaf => gedragingen && decide (vanaf ≤ d)
  | .opiumwet b gehandeld => gehandeld && b.geslotenOp d
  | .woningwet vanaf => decide (vanaf ≤ d)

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

/-- De nabestaanden kunnen op de dag van het overlijden al opzeggen. -/
theorem art7_229_zelfdeDag : let d := Datum.nr ⟨2026, 3, 1⟩; let n : Huurdersnalatenschap := { overleden := d, erfgenamen := 2, ervendeKinderen := 2 }
    n.magOpzeggen .erfgenamen { object := voorbeeldKantoor, redelijkeBezwarenVerwacht := true } ⟨d, Datum.nr ⟨2026, 4, 1⟩, []⟩ = true := by decide +kernel

/-- Een nieuwe eigenaar is geen houder van een beperkt recht; voor hem geldt art. 7:226 en niet 7:227. En de huur van een kale akker of parkeerplaats kan wel zonder rechter worden ontbonden. -/
theorem art7_227_eigenaar (b : Bool) (d : Dag) : Huurhandeling.overdracht.moetNalaten b = false ∧ Huurontbindingsgrond.tekortHuurder.zonderRechter (.zaak voorbeeldPerceel .anders false) d = true := ⟨rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
