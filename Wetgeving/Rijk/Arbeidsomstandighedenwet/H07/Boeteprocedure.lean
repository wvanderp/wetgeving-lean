import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Boete
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Uitspraakregels
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H10.Mandaat
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H07.Overtredingen

/-!
# Arbeidsomstandighedenwet, art. 34 lid 1–2 en 10–11, 36–38, 43 en 45: de weg naar de boete

Bron: BWBR0010346, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0010346/2026-07-01>

De procedure staat vooral in titel 5.4 van de Algemene wet bestuursrecht. Deze wet voegt er iets aan toe voor het slachtoffer en voor wie de boete oplegt.
-/

namespace Wetgeving.Arbeidsomstandighedenwet

/-- Het boeterapport (art. 36 met art. 5:48 Awb). -/
@[artikel "36" 1, artikel "36" 2, artikel "36" 3]
structure Arborapport where
  awb : Awb.Boeterapport
  /-- Lid 1: er is een andere betrokkene, zoals het slachtoffer. -/
  andereBetrokkene : Bool
  /-- Lid 1: het rapport noemt hem. -/
  betrokkeneVermeld : Bool
  /-- Lid 2: gestuurd aan de ambtenaar die de boete oplegt. -/
  aanBoeteoplegger : Bool
  /-- Lid 3: de betrokkene kreeg een afschrift. -/
  afschriftBetrokkene : Bool
  deriving DecidableEq, Repr

/-- Art. 36: het rapport voldoet aan de Awb en aan deze wet. -/
@[artikel "36" 1, artikel "36" 2, artikel "36" 3]
def Arborapport.voldoet (r : Arborapport) : Bool := r.awb.voldoet && r.aanBoeteoplegger && (!r.andereBetrokkene || (r.betrokkeneVermeld && r.afschriftBetrokkene))

/-- **Een rapport dat het slachtoffer verzwijgt, deugt niet, ook al is het volgens de Awb in orde.** -/
theorem rapport_slachtoffer (r : Arborapport) (h : r.andereBetrokkene = true) (hv : r.betrokkeneVermeld = false) : r.voldoet = false := by simp [Arborapport.voldoet, h, hv]

/-- Wie een afschrift van de boetebeschikking krijgt (art. 37). -/
@[artikel "37"]
inductive Beschikkingontvanger where
  /-- Een andere betrokkene, zoals het slachtoffer. -/
  | betrokkene
  /-- Een nabestaande, "in voorkomend geval". -/
  | nabestaande (gevraagd : Bool)
  deriving DecidableEq, Repr

/-- Art. 37: hij krijgt het afschrift; nabestaanden alleen als zij erom vragen. -/
@[artikel "37"]
def Beschikkingontvanger.krijgt : Beschikkingontvanger → Bool
  | .betrokkene => true
  | .nabestaande gevraagd => gevraagd

/-- Het slachtoffer hoeft nergens om te vragen, zijn familie wel. -/
theorem nabestaande_vraagt (b : Beschikkingontvanger) : b.krijgt = false ↔ b = .nabestaande false := by
  cases b with
  | betrokkene => decide
  | nabestaande g => cases g <;> decide

/-- Wie de boete oplegt (art. 34 lid 1 en 2). -/
@[artikel "34" 1, artikel "34" 2]
structure Boeteoplegger where
  /-- Aangewezen door Onze Minister en onder hem werkzaam. -/
  aangewezen : Bool
  /-- Hij is ook als toezichthouder aangewezen. -/
  toezichthouder : Bool
  /-- Hij maakte zelf het rapport op. -/
  maakteRapport : Bool := false
  deriving DecidableEq, Repr

/-- Art. 34 lid 1 en 2: hij kan de boete opleggen. -/
@[artikel "34" 1, artikel "34" 2]
def Boeteoplegger.bevoegd (b : Boeteoplegger) : Bool := b.aangewezen && !b.toezichthouder

/-- **Wie controleert, beboet niet.** De Awb verbiedt alleen dat degene die het rapport maakte zelf de boete oplegt (art. 10:3 lid 4); deze wet sluit elke toezichthouder uit. -/
theorem controleur_beboetNiet (a m : Bool) (z : Bool) : (Boeteoplegger.mk a true m).bevoegd = false ∧
    Awb.art10_3_mandaatMogelijk {} { boeteMaximum := some (maximumBoete z), maakteRapport := true } = false ∧
    Awb.art10_3_mandaatMogelijk {} { boeteMaximum := some (maximumBoete z), maakteRapport := false } = true :=
  ⟨by simp [Boeteoplegger.bevoegd], by cases z <;> decide, by cases z <;> decide⟩

/-- Art. 34 lid 10, tweede zin: de zwaardere procedure van art. 5:53 Awb geldt altijd. -/
@[artikel "34" 10]
def zwareProcedure (_beleidsbedrag : Nat) : Bool := true

/-- **Art. 34 lid 10 herhaalt wat de Awb al zegt.** Omdat het maximum ver boven € 340 ligt, geldt de zwaardere procedure toch al, ook voor een kleine boete. -/
theorem zwareProcedure_volgtUitAwb (z : Bool) (b : Nat) : Awb.art5_53_geldt (maximumBoete z) = zwareProcedure b := by cases z <;> rfl

/-- **Zonder rapport en zonder zienswijze geen arboboete**, hoe laag zij ook is. -/
theorem arboboete_rapportNodig (p : Awb.Boeteprocedure) (b : Nat) (h : Awb.afdeling5_4_2_voldaan (zwareProcedure b) p = true) : p.rapport.isSome = true ∧ p.uitnodiging.isSome = true :=
  Awb.art5_53_rapportEnZienswijze p h

/-- Wat de rechter met de hoogte van de boete kan (art. 34 lid 11). -/
@[artikel "34" 11]
inductive Boetewijziging where
  | verlagen | verhogen
  deriving DecidableEq, Repr

/-- Art. 34 lid 11: de rechter kan de boete ook verhogen, "in afwijking van artikel 8:69" Awb. -/
@[artikel "34" 11]
def rechterMagWijzigen (_ : Boetewijziging) : Bool := true

vereist AlgemeneWetBestuursrecht art "8:69" voor rechterMagWijzigen omdat "art. 34 lid 11: de gewone grenzen van het beroep"

/-- Volgens art. 8:69 Awb: buiten wat partijen aanvoeren, mag de rechter niet gaan. Alleen degene die is beboet, gaat in beroep, en hij vraagt nooit om een hogere boete. -/
def Boetewijziging.volgensAwb : Boetewijziging → Bool
  | .verlagen => Awb.Uitspraakgrondslag.dossier.aanvulling != .magNiet
  | .verhogen => Awb.Uitspraakgrondslag.buitenHetGeschil.aanvulling != .magNiet

/-- **In beroep gaan is hier niet zonder risico.** Onder de gewone regels kan de rechter een boete alleen verlagen; bij een arboboete kan hij haar ook verhogen. -/
theorem beroep_metRisico (w : Boetewijziging) : (rechterMagWijzigen w ≠ w.volgensAwb ↔ w = .verhogen) ∧ Awb.Uitspraakgrondslag.buitenHetGeschil.aanvulling = .magNiet := by
  cases w <;> decide

/-- Art. 38: wie een boete kreeg, moet de boeteoplegger desgevraagd inlichten over wat voor de tenuitvoerlegging van belang is. -/
@[artikel "38"]
def art38_inlichten (beboet gevraagd vanBelangVoorInning : Bool) (aan : Boeteoplegger) : Bool := beboet && gevraagd && vanBelangVoorInning && aan.bevoegd

/-- Een inspecteur kan zich niet op art. 38 beroepen. -/
theorem art38_nietToezichthouder (b g v a m : Bool) : art38_inlichten b g v ⟨a, true, m⟩ = false := by simp [art38_inlichten, Boeteoplegger.bevoegd]

/-- Art. 43: de laatste dag om een onterechte boete terug te betalen: zes weken nadat dat is vastgesteld. -/
@[artikel "43"]
def art43_uiterlijk (vastgesteld : Dag) : Option Dag := AlgemeneTermijnenwet.einddag vastgesteld (.weken 6)

/-- Een uitspraak van maandag 2 maart 2026: uiterlijk maandag 13 april staat het geld terug, en nooit eerder dan zes weken loopt de termijn af. -/
theorem art43_zesWeken (v e : Nat) : art43_uiterlijk (Datum.nr ⟨2026, 3, 2⟩) = some (Datum.nr ⟨2026, 4, 13⟩) ∧ (art43_uiterlijk v = some e → v + 42 ≤ e) :=
  ⟨by decide +kernel, fun h => AlgemeneTermijnenwet.einddag_nietVroeger v 6 e h⟩

/-! ## Overgangsrecht (art. 45) -/

/-- De dag waarop de wet van 25 januari 2017 (Stb. 2017, 22) in werking trad. -/
@[artikel "45"]
def ingangWet2017 : Datum := ⟨2017, 7, 1⟩

/-- Art. 45: geldt voor schriftelijke afspraken van vóór 1 juli 2017 nog het oude art. 14 lid 4? Tot zij aflopen, "doch uiterlijk tot een jaar na inwerkingtreding". -/
@[artikel "45"]
def art45_oudRecht (gemaakt afloop op : Datum) : Bool :=
  decide (gemaakt.nr < ingangWet2017.nr) && decide (op.nr < afloop.nr) && decide (op.nr < (ingangWet2017.plusJaren 1).nr)

/-- **Oude contracten met arbodiensten hebben hun respijt gehad.** Sinds 1 juli 2018 geldt voor allemaal de nieuwe eis van een schriftelijke overeenkomst, hoe lang het contract ook nog loopt. -/
theorem art45_uitgewerkt (g a d : Datum) (h : Datum.nr ⟨2018, 7, 1⟩ ≤ d.nr) : art45_oudRecht g a d = false := by
  have : (ingangWet2017.plusJaren 1).nr = Datum.nr ⟨2018, 7, 1⟩ := by decide +kernel
  have h2 : ¬ d.nr < (ingangWet2017.plusJaren 1).nr := by rw [this]; exact Nat.not_lt.2 h
  simp [art45_oudRecht, h2]

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Bij een rapport met een slachtoffer horen vermelding, afschrift en doorzending; zonder slachtoffer alleen het laatste. -/
theorem rapport_elkeEis (r : Awb.Boeterapport) (h : r.voldoet = true) (v b a : Bool) : (Arborapport.mk r true v b a).voldoet = (b && v && a) ∧ (Arborapport.mk r false v b a).voldoet = b := by
  simp [Arborapport.voldoet, h, Bool.and_assoc]

/-- Inlichtingen geeft alleen wie is beboet, als erom wordt gevraagd en het voor de inning telt. -/
theorem art38_elkeEis (b g v m : Bool) : art38_inlichten b g v ⟨true, false, m⟩ = (b && g && v) := by cases b <;> cases g <;> cases v <;> rfl

/-- Een boeteoplegger die niet is aangewezen, kan geen boete opleggen. -/
theorem boeteoplegger_aangewezen (a m : Bool) : (Boeteoplegger.mk a false m).bevoegd = a := by cases a <;> rfl

/-- Tot 1 juli 2018 gold voor een lopende oude afspraak nog het oude recht, maar niet voor een afspraak van na de wijziging of een die al was afgelopen. -/
theorem art45_toen : art45_oudRecht ⟨2016, 1, 1⟩ ⟨2020, 1, 1⟩ ⟨2018, 6, 30⟩ = true ∧ art45_oudRecht ⟨2017, 7, 1⟩ ⟨2020, 1, 1⟩ ⟨2018, 6, 30⟩ = false ∧ art45_oudRecht ⟨2016, 1, 1⟩ ⟨2018, 1, 1⟩ ⟨2018, 6, 30⟩ = false := by
  decide +kernel

end Wetgeving.Arbeidsomstandighedenwet
