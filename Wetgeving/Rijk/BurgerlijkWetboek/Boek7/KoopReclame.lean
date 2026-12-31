import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Derdenbescherming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten

/-!
# Burgerlijk Wetboek Boek 7, titel 1, afdeling 8, 10 en 12: recht van reclame, koop van vermogensrechten en ruil (art. 7:39–7:44 en 7:47–7:50)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Met het recht van reclame haalt een verkoper een onbetaalde zaak terug, ook uit een faillissement. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het recht van reclame (art. 7:39–7:44) -/

/-- Wat de koper met de zaak deed (art. 7:42). -/
@[artikel "7:42" 1, artikel "7:42" 2]
structure Doorlevering where
  overdracht : Overdracht
  /-- Lid 2: geen eigendom maar vruchtgebruik of pand. -/
  alleenBeperktRecht : Bool := false
  omNiet : Bool := false
  /-- De derde moest redelijkerwijs verwachten dat de verkoper zou reclameren. -/
  moestReclameVerwachten : Bool := false
  /-- De zaak bleef in handen van de koper. -/
  blijftBijKoper : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:42: vervalt hierdoor het recht van reclame? Bij overdracht volgens art. 3:90 lid 1 of 3:91, en ook bij vruchtgebruik of pand, tegen een tegenprestatie en aan een derde die niets hoefde te verwachten. -/
@[artikel "7:42" 1, artikel "7:42" 2]
def Doorlevering.reclameVervalt (l : Doorlevering) : Bool :=
  !l.blijftBijKoper && !l.omNiet && !l.moestReclameVerwachten && (l.alleenBeperktRecht || (l.overdracht.geldig && [Levering.bezitsverschaffing, .machtsverschaffing].contains l.overdracht.levering))

/-- Handelspapier, zoals een wissel, dat de koper voor de prijs accepteerde (art. 7:43). -/
@[artikel "7:43"]
inductive Handelspapier where
  | geen
  | volledigePrijs
  /-- Voor een deel. `zekerheid`: de verkoper stelt zekerheid voor wat de koper door zijn acceptatie zou moeten betalen. -/
  | deelPrijs (zekerheid : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:43: laat het papier reclame toe? -/
@[artikel "7:43"]
def Handelspapier.laatToe : Handelspapier → Bool
  | .geen => true
  | .volledigePrijs => false
  | .deelPrijs z => z

/-- De koper is insolvent (art. 7:40). -/
@[artikel "7:40" 1, artikel "7:40" 2]
structure Koperinsolventie where
  /-- Lid 2: schuldsanering; anders faillissement of surseance. -/
  schuldsanering : Bool := false
  /-- Lid 2: de koop kwam pas na de uitspraak tot schuldsanering tot stand. -/
  koopNaUitspraak : Bool := false
  /-- De laatste dag van de redelijke termijn die de verkoper stelde. -/
  termijnTot : Dag
  /-- De dag waarop de curator (of koper en bewindvoerder) betaalde of zekerheid stelde. -/
  betaaldOfZekerheid : Option Dag := none
  deriving DecidableEq, Repr

vereist Faillissementswet art "1" voor Koperinsolventie omdat "art. 7:40 lid 1: wanneer iemand in staat van faillissement is"
vereist Faillissementswet art "214" voor Koperinsolventie omdat "art. 7:40 lid 1: surseance van betaling"
vereist Faillissementswet art "284" voor Koperinsolventie omdat "art. 7:40 lid 2: de schuldsaneringsregeling natuurlijke personen"

/-- Art. 7:40: heeft de terugvordering geen gevolg omdat op tijd is betaald of zekerheid is gesteld? -/
@[artikel "7:40" 1, artikel "7:40" 2]
def Koperinsolventie.houdtZaak (i : Koperinsolventie) : Bool := !(i.schuldsanering && i.koopNaUitspraak) && i.betaaldOfZekerheid.any (· ≤ i.termijnTot)

/-- Een verkoper die een onbetaalde zaak terugvordert (art. 7:39–7:44). -/
@[artikel "7:39" 1, artikel "7:41", artikel "7:42" 1, artikel "7:43", artikel "7:44"]
structure Reclamerecht where
  zaak : Goed := voorbeeldFiets
  afgeleverd : Bool := true
  /-- De betaling, als verbintenis van de koper. -/
  betaling : Tekortkoming
  vorm : Verklaringsvorm := .schriftelijk
  /-- Art. 7:41: de zaak is nog in dezelfde staat als bij de aflevering. -/
  zelfdeStaat : Bool := true
  doorlevering : Option Doorlevering := none
  papier : Handelspapier := .geen
  /-- Art. 7:44: de dag waarop de zaak bij de koper, of bij iemand voor hem, is opgeslagen. -/
  opgeslagen : Dag
  insolventie : Option Koperinsolventie := none
  deriving DecidableEq, Repr

namespace Reclamerecht

/-- Art. 7:44: de laatste dag om te reclameren: zes weken na de opeisbaarheid en zestig dagen na de opslag moeten allebei voorbij zijn. Leeskeuze: de dag van de opslag telt zelf niet mee, en de Algemene termijnenwet geldt. -/
@[artikel "7:44"]
def laatsteDag (r : Reclamerecht) : Option Dag :=
  (AlgemeneTermijnenwet.einddag r.betaling.opeisbaar (.weken 6)).bind fun a => (AlgemeneTermijnenwet.einddag r.opgeslagen (.dagen 60)).map (max a)

/-- Art. 7:39 lid 1: gaat het om een roerende zaak die geen registergoed is? -/
@[artikel "7:39" 1]
def roerendeZaak (r : Reclamerecht) : Bool := !r.zaak.registergoed && match r.zaak with
  | .zaak o _ => art3_3_lid2_roerend o
  | _ => false

/-- Art. 7:39 lid 1 en 7:41–7:44: heeft de verkoper op dag `d` de bevoegdheid? Aan de eisen voor ontbinding (art. 6:265) moet zijn voldaan, dus de koper is meestal al in verzuim. -/
@[artikel "7:39" 1, artikel "7:41", artikel "7:42" 1, artikel "7:43", artikel "7:44"]
def bevoegd (r : Reclamerecht) (d : Dag) : Bool :=
  r.roerendeZaak && r.afgeleverd && r.betaling.magOntbinden d true && r.zelfdeStaat && !r.doorlevering.any (·.reclameVervalt) && r.papier.laatToe && r.laatsteDag.any (d ≤ ·)

/-- Art. 7:39 lid 1 en 7:40: heeft een verklaring op dag `d` gevolg, zodat de koop is ontbonden en het recht van de koper eindigt? -/
@[artikel "7:39" 1, artikel "7:40" 1]
def werkt (r : Reclamerecht) (d : Dag) : Bool := r.bevoegd d && r.vorm.voldoet true && !r.insolventie.any (·.houdtZaak)

end Reclamerecht

/-- Een onbetaalde levering: op 2 maart 2026 geleverd, te betalen tot en met die dag. -/
def voorbeeldReclame : Reclamerecht := let d := Datum.nr ⟨2026, 3, 2⟩; { betaling := { opeisbaar := d, oorzaak := { schuld := true }, gronden := [.termijn d] }, opgeslagen := d }

/-- **Een leverancier kan onbetaalde spullen terughalen, zelfs uit een faillissement, maar niet lang.** Geleverd op 2 maart 2026: tot en met 1 mei. Zijn de zakken cement al gebruikt, doorverkocht of met een wissel betaald, dan kan het niet meer; betaalt de curator op tijd, dan ook niet. -/
theorem art7_39_leverancier : let r := voorbeeldReclame; let d := Datum.nr ⟨2026, 4, 1⟩; let door : Doorlevering := { overdracht := { goed := voorbeeldFiets, levering := .bezitsverschaffing } }
    r.laatsteDag = some (Datum.nr ⟨2026, 5, 1⟩) ∧ r.werkt d = true ∧ r.werkt (Datum.nr ⟨2026, 5, 1⟩) = true ∧ r.werkt (Datum.nr ⟨2026, 5, 2⟩) = false ∧ r.werkt (Datum.nr ⟨2026, 3, 2⟩) = false ∧ { r with vorm := .mondeling }.werkt d = false ∧ { r with zelfdeStaat := false }.werkt d = false ∧
    { r with doorlevering := some door }.werkt d = false ∧ { r with papier := .volledigePrijs }.werkt d = false ∧ { r with papier := .deelPrijs true }.werkt d = true ∧ { r with papier := .deelPrijs false }.werkt d = false ∧ { r with zaak := voorbeeldGrond }.werkt d = false ∧
    { r with zaak := .vordering .aanToonder }.werkt d = false ∧ { r with afgeleverd := false }.werkt d = false ∧ { r with insolventie := some { termijnTot := d } }.werkt d = true ∧ { r with insolventie := some { termijnTot := d, betaaldOfZekerheid := some d } }.werkt d = false := by decide +kernel

/-- **Wie de spullen cadeau kreeg, of wist dat zij niet waren betaald, moet ze teruggeven.** Hetzelfde geldt zolang de zaak bij de koper bleef staan. Een pandhouder te goeder trouw is beschermd, ook als de zaak alleen is verpand. -/
theorem art7_42_derde : let door : Doorlevering := { overdracht := { goed := voorbeeldFiets, levering := .bezitsverschaffing } }
    door.reclameVervalt = true ∧ { door with omNiet := true }.reclameVervalt = false ∧ { door with moestReclameVerwachten := true }.reclameVervalt = false ∧ { door with blijftBijKoper := true }.reclameVervalt = false ∧ { door with alleenBeperktRecht := true, overdracht := { door.overdracht with levering := .akte } }.reclameVervalt = true ∧
    { door with overdracht := { goed := voorbeeldFiets, levering := .machtsverschaffing, omstandigheden := { voorwaarde := some .opschortend } } }.reclameVervalt = true ∧ { door with overdracht := { goed := voorbeeldFiets, levering := .akte, omstandigheden := { inMachtVervreemder := false } } }.reclameVervalt = false := by decide

/-- **Beide termijnen moeten om zijn**: staat de zaak er al lang maar is de rekening pas later opeisbaar, dan tellen de zes weken. -/
theorem art7_44_beide : let r := voorbeeldReclame; let later := Datum.nr ⟨2026, 6, 1⟩
    { r with betaling := { r.betaling with opeisbaar := later } }.laatsteDag = some (Datum.nr ⟨2026, 7, 13⟩) ∧ { r with opgeslagen := later }.laatsteDag = some (Datum.nr ⟨2026, 7, 31⟩) := by decide +kernel

/-- Bij schuldsanering mag de betaling de zaak alleen redden als de koop van vóór de uitspraak is. Een te late betaling redt nooit. -/
theorem art7_40_lid2 (t : Dag) (k : Bool) : ({ schuldsanering := true, koopNaUitspraak := k, termijnTot := t, betaaldOfZekerheid := some t } : Koperinsolventie).houdtZaak = !k ∧ ({ koopNaUitspraak := k, termijnTot := t, betaaldOfZekerheid := some t } : Koperinsolventie).houdtZaak = true ∧
    ({ schuldsanering := k, termijnTot := t, betaaldOfZekerheid := some (t + 1) } : Koperinsolventie).houdtZaak = false := by
  cases k <;> simp [Koperinsolventie.houdtZaak, Nat.not_succ_le_self]

/-- Art. 7:39 lid 2 en 3: hoeveel delen de verkoper terug kan vorderen en wat hij daarbij teruggeeft. Is een bepaald deel onbetaald (`bepaaldDeel`), dan dat deel. Anders een evenredig deel als het geleverde te verdelen is; en anders alleen alles, tegen teruggave van het betaalde. Hele delen, naar beneden afgerond. -/
@[artikel "7:39" 2, artikel "7:39" 3]
def art7_39_omvang (r : Ruil) (bepaaldDeel : Option Nat) (verdeelbaar : Bool) : Nat × Nat := match bepaaldDeel with
  | some n => (min n r.geleverd, 0)
  | none => if verdeelbaar then ((r.prijs - r.betaald) * r.geleverd / r.prijs, 0) else (r.geleverd, r.betaald)

/-- **Van tien balen waarvan er zes zijn betaald, kan de verkoper er vier terughalen; van één machine die voor zes tiende is betaald, de hele, tegen teruggave van het geld.** Dat stemt bij delen overeen met gedeeltelijke ontbinding (art. 6:270): over de zes balen is de prijs precies betaald. -/
theorem art7_39_balen : let r : Ruil := ⟨100000, 60000, 10, 10⟩
    art7_39_omvang r none true = (4, 0) ∧ art7_39_omvang r (some 3) true = (3, 0) ∧ art7_39_omvang ⟨100000, 60000, 1, 1⟩ none false = (1, 60000) ∧ r.prijsNa 4 = r.betaald ∧ r.ongedaan 4 = (0, 4) := by decide

/-! ## Koop van een vermogensrecht en van een nalatenschap (art. 7:47 en 7:48) -/

/-- Art. 7:47: geldt een regel van afdeling 1–9 ook bij de koop van een vermogensrecht, zoals een vordering of een octrooi? Voor zover dat bij de aard van het recht past en titel 1AA niet geldt. -/
@[artikel "7:47"]
def art7_47_regelGeldt (g : Goed) (pastBijAard onderTitel1AA : Bool) : Bool := match g with
  | .zaak .. => true
  | _ => pastBijAard && !onderTitel1AA

/-- **Wie een vordering koopt, kan klagen dat zij niet bestaat, maar hoeft haar niet op te halen.** Een zaak valt altijd onder de koopregels, een digitale licentie voor een consument niet. -/
theorem art7_47_vordering (o : Object) (t p a : Bool) : art7_47_regelGeldt (.vordering .opNaam) true false = true ∧ art7_47_regelGeldt (.vordering .opNaam) false a = false ∧ art7_47_regelGeldt (.anderRecht false) p true = false ∧ art7_47_regelGeldt (.zaak o t) p a = true := by
  cases p <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- De verkoop van een nalatenschap (art. 7:48). -/
@[artikel "7:48" 1, artikel "7:48" 2, artikel "7:48" 3]
structure Nalatenschapsverkoop where
  /-- Lid 1: de goederen zijn stuk voor stuk opgegeven. -/
  stukVoorStuk : Bool := false
  /-- Lid 2: wat de verkoper al aan vruchten genoot, inde of voor vervreemde goederen moet vergoeden. -/
  vruchtenGeindVervreemd : Nat := 0
  /-- Lid 3: wat hij voor schulden en lasten van de nalatenschap betaalde. -/
  schuldenBetaald : Nat := 0
  /-- Lid 3: wat hij zelf van de nalatenschap te vorderen had. -/
  eigenVordering : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:48 lid 1: staat de verkoper alleen in voor zijn hoedanigheid van erfgenaam, en niet voor de afzonderlijke goederen? -/
@[artikel "7:48" 1]
def Nalatenschapsverkoop.alleenErfgenaam (n : Nalatenschapsverkoop) : Bool := !n.stukVoorStuk

/-- Art. 7:48 lid 2 en 3: wat de verkoper en wat de koper boven de prijs aan de ander moet betalen. -/
@[artikel "7:48" 2, artikel "7:48" 3]
def Nalatenschapsverkoop.afrekening (n : Nalatenschapsverkoop) : Nat × Nat := (n.vruchtenGeindVervreemd, n.schuldenBetaald + n.eigenVordering)

/-- **Wie zijn erfenis verkoopt, verkoopt een sprong in het duister**: blijkt de Rembrandt vals, dan is dat voor de koper, tenzij het schilderij apart was genoemd. Wat er al uit is gehaald en wat er al voor is betaald, wordt verrekend. -/
theorem art7_48_rembrandt : ({} : Nalatenschapsverkoop).alleenErfgenaam = true ∧ ({ stukVoorStuk := true } : Nalatenschapsverkoop).alleenErfgenaam = false ∧ ({ vruchtenGeindVervreemd := 5000, schuldenBetaald := 2000, eigenVordering := 1000 } : Nalatenschapsverkoop).afrekening = (5000, 3000) := by decide

/-! ## Ruil (art. 7:49 en 7:50) -/

/-- Art. 7:49: is dit ruil: zaak tegen zaak? -/
@[artikel "7:49"]
def art7_49_ruil (c : Contract) (tegenprestatieIsZaak : Bool) : Bool := c.prestatie == .zaakGeven && c.tegenprestatie == .anders && tegenprestatieIsZaak

/-- Art. 7:50: de ene kant van een ruil als koop: wie de zaak geeft, is verkoper; wie haar krijgt, is koper. -/
@[artikel "7:50"]
def art7_50_kant (gever ontvanger : Partij) (zaak : Object) : Koopfeiten := { contract := ⟨.zaakGeven, .geld⟩, zaak := zaak, verkoper := gever, koper := ontvanger }

/-- **Ruilt een klant zijn oude telefoon bij de winkel tegen een andere, dan is hij beschermd voor wat hij krijgt, de winkel niet voor wat zij krijgt.** Ruil zelf is geen koop en geen schenking. -/
theorem art7_50_inruil : art7_49_ruil ⟨.zaakGeven, .anders⟩ true = true ∧ art7_1_koop ⟨.zaakGeven, .anders⟩ = false ∧ art7_49_ruil ⟨.zaakGeven, .geld⟩ true = false ∧ art7_49_ruil ⟨.zaakGeven, .anders⟩ false = false ∧ (art7_50_kant ⟨false, true⟩ ⟨true, false⟩ {}).consumentenkoop = true ∧
    (art7_50_kant ⟨true, false⟩ ⟨false, true⟩ {}).consumentenkoop = false ∧ (art7_50_kant ⟨true, false⟩ ⟨true, false⟩ {}).consumentenkoop = false := by decide

end Wetgeving.BurgerlijkWetboek
