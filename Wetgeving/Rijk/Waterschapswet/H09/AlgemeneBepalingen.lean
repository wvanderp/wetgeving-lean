import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Termijnen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Dwangbevel
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.AlgemeneBepalingen
import Wetgeving.Rijk.Gemeentewet.H08.AlgemeneBepalingen
import Wetgeving.Rijk.Gemeentewet.H08.Verhouding
import Wetgeving.Rijk.Waterschapswet.H08.Secretaris

/-!
# Waterschapswet, hoofdstuk IX: algemene bepalingen (art. 56–61, 68, 70 en 172)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Art. 62–67, 69 en 71–76 zijn vervallen; bestuursdwang en bekendmaking staan in de Awb en de Bekendmakingswet.
-/

namespace Wetgeving.Waterschapswet

open Gemeentewet (Art108_Bevoegdheid)

/-! ## Art. 56: taken uit het reglement, en medebewind -/

/-- Waarop het waterschapsbestuur zich voor een regeling of besluit beroept (art. 56). -/
@[artikel "56" 1, artikel "56" 2]
inductive Bevoegdheidsbron where
  /-- Lid 1: een taak; `inReglement`: het reglement draagt haar op. -/
  | taak (t : Taak) (inReglement : Bool)
  /-- Lid 2: gevorderd bij wet, algemene maatregel van bestuur of provinciale verordening. -/
  | gevorderd (door : Gemeentewet.Informatiegrondslag)
  /-- Een ander belang, zoals werkgelegenheid. -/
  | anderBelang
  deriving DecidableEq, Repr

/-- Art. 56 lid 1 en 2: is het waterschapsbestuur bevoegd tot regeling en bestuur? -/
@[artikel "56" 1, artikel "56" 2]
def Bevoegdheidsbron.bevoegd : Bevoegdheidsbron → Bool
  | .taak _ inReglement => inReglement
  | .gevorderd door => door != .ministerieleRegeling
  | .anderBelang => false

/-- Art. 56: is dit een eigen taak (lid 1) of een gevorderde (lid 2)? -/
@[artikel "56" 1, artikel "56" 2]
def Bevoegdheidsbron.soort : Bevoegdheidsbron → Option Art108_Bevoegdheid
  | .taak _ _ => some .autonomie
  | .gevorderd _ => some .medebewind
  | .anderBelang => none

/-- **Een gemeente mag zich met haar hele huishouding bemoeien, een waterschap alleen met de taken uit zijn reglement.** Beheert het geen wegen, dan kan het er ook geen regels over stellen. Een ministeriële regeling kan niets van een waterschap vorderen. -/
theorem art56_functioneel (t : Taak) (r : Bool) : (Bevoegdheidsbron.taak t r).bevoegd = r ∧ Bevoegdheidsbron.anderBelang.bevoegd = false ∧
    ([.wet, .amvb, .provincialeVerordening, .ministerieleRegeling] : List Gemeentewet.Informatiegrondslag).map (fun g => (Bevoegdheidsbron.gevorderd g).bevoegd) = [true, true, true, false] ∧
    Bevoegdheidsbron.anderBelang.soort = none ∧ (Bevoegdheidsbron.gevorderd .wet).soort = some .medebewind ∧ (Bevoegdheidsbron.taak t r).soort = some .autonomie := by cases t <;> cases r <;> decide

/-! ## Art. 57–59: Rijk, provincie en hogere regels -/

/-- Art. 57: krijgt het waterschapsbestuur van minister of provincie desgevraagd standpunten en overleg? Alleen het geven van standpunten wijkt voor het openbaar belang; overleg niet. -/
@[artikel "57"]
def art57_krijgt (gevraagd vanBelangVoorWaterschap openbaarBelangVerzetZich overleg : Bool) : Bool := gevraagd && vanBelangVoorWaterschap && (overleg || !openbaarBelangVerzetZich)

/-- **Overleg kan een minister niet weigeren met een beroep op het openbaar belang**, het geven van zijn voornemens wel. -/
theorem art57_overleg (g b v : Bool) : art57_krijgt g b v true = (g && b) ∧ art57_krijgt g b v false = (g && b && !v) := by cases g <;> cases b <;> cases v <;> decide

/-- Aan wie bericht en raad wordt gegeven (art. 58). -/
@[artikel "58" 1, artikel "58" 2]
inductive Vrager where
  | minister | provincie
  deriving DecidableEq, Repr

/-- Art. 58 lid 1: wie van bericht en raad dient: het dagelijks bestuur, tenzij het uitdrukkelijk van het algemeen bestuur wordt verlangd. -/
@[artikel "58" 1]
def art58_wie (uitdrukkelijkVanAlgemeenBestuur : Bool) : Orgaan := if uitdrukkelijkVanAlgemeenBestuur then .algemeenBestuur else .dagelijksBestuur

/-- Art. 58 lid 2: loopt het verzoek via gedeputeerde staten? Bij een minister, tenzij het alleen om feitelijke inlichtingen gaat. -/
@[artikel "58" 2]
def art58_viaGedeputeerdeStaten (v : Vrager) (alleenFeitelijk : Bool) : Bool := v == .minister && !alleenFeitelijk

/-- De minister mag een waterschap zelf om cijfers vragen, maar om advies alleen via de provincie. -/
theorem art58_route (v : Vrager) (f u : Bool) : (art58_viaGedeputeerdeStaten v f = true ↔ v = .minister ∧ f = false) ∧ (art58_wie u = .algemeenBestuur ↔ u = true) ∧ art58_wie u ≠ .voorzitter := by cases v <;> cases f <;> cases u <;> decide

/-- Art. 59 lid 1: het waterschap blijft bevoegd in een onderwerp dat een wet, AMvB of provinciale verordening regelt, zolang zijn verordening daar niet mee in strijd is. -/
@[artikel "59" 1]
def art59_lid1_toegestaan (_hogereRegelingVoorziet inStrijd : Bool) : Bool := !inStrijd

/-- Art. 59 lid 2: een bepaling vervalt van rechtswege als een hogere regeling in haar onderwerp voorziet. Interpretatiekeuze, zoals bij art. 122 Gemeentewet: alleen een hogere regeling die later komt; de tekst zegt hier zelf "nadat deze zijn vastgesteld". -/
@[artikel "59" 2]
def art59_lid2_vervallen (b : Gemeentewet.Verordeningsbepaling) : Bool := b.zelfdeOnderwerp && b.hogereRegelingIsLater

/-- Art. 59: heeft de bepaling (nog) kracht? -/
@[artikel "59" 1, artikel "59" 2]
def verordeningsbepalingGeldt (b : Gemeentewet.Verordeningsbepaling) : Bool := art59_lid1_toegestaan b.zelfdeOnderwerp b.strijdig && !art59_lid2_vervallen b

/-- Een aanvulling op een wet mag; komt er later een wet over hetzelfde, dan vervalt de keur op dat punt, ook zonder strijd. -/
theorem art59_kracht (z l s : Bool) : verordeningsbepalingGeldt ⟨z, l, s⟩ = (!s && !(z && l)) := by cases z <;> cases l <;> cases s <;> decide

/-! ## Art. 60 en 70: taakverwaarlozing -/

/-- Wie een gevorderde beslissing neemt (art. 60). -/
@[artikel "60" 1, artikel "60" 2]
inductive Voorziener where
  | orgaan (o : Orgaan)
  /-- Lid 2: namens het dagelijks bestuur en ten laste van het waterschap. -/
  | gedeputeerdeStaten
  deriving DecidableEq, Repr

/-- Een gevorderde beslissing die uitblijft (art. 60). -/
@[artikel "60" 1, artikel "60" 2, artikel "60" 3]
structure Verzuim where
  /-- Lid 1: gevorderd bij wet, AMvB of provinciale verordening. -/
  gevorderd : Bool
  /-- Het algemeen of het dagelijks bestuur nam de beslissing niet, of niet naar behoren. -/
  algemeenBestuurInGebreke : Bool
  dagelijksBestuurInGebreke : Bool
  spoed : Bool
  /-- Lid 3: het dagelijks bestuur kreeg een termijn, en die is voorbij. -/
  termijnVoorbij : Bool
  deriving DecidableEq, Repr

/-- Art. 60: wie nu voorziet; `none`: niemand hoeft of mag ingrijpen. Eerst het dagelijks bestuur, daarna gedeputeerde staten. -/
@[artikel "60" 1, artikel "60" 2, artikel "60" 3]
def Verzuim.voorziener (v : Verzuim) : Option Voorziener :=
  if !v.gevorderd then none
  else if v.dagelijksBestuurInGebreke then (if v.spoed || v.termijnVoorbij then some .gedeputeerdeStaten else none)
  else if v.algemeenBestuurInGebreke then some (.orgaan .dagelijksBestuur) else none

/-- **In zijn eigen taak kan niemand een waterschap vervangen, ook gedeputeerde staten niet.** Bij een gevorderde taak krijgt het dagelijks bestuur eerst zelf de kans, en zonder spoed nog een termijn. -/
theorem verzuim_volgorde (a d s t : Bool) : (Verzuim.mk false a d s t).voorziener = none ∧ (Verzuim.mk true true false s t).voorziener = some (.orgaan .dagelijksBestuur) ∧ (Verzuim.mk true a true false false).voorziener = none ∧
    (Verzuim.mk true a true true false).voorziener = some .gedeputeerdeStaten ∧ (Verzuim.mk true a true false true).voorziener = some .gedeputeerdeStaten ∧ (Verzuim.mk true false false s t).voorziener = none := by
  cases a <;> cases d <;> cases s <;> cases t <;> decide

/-! ## Art. 61, 68 en 70: bestuursdwang -/

/-- Art. 61 lid 1–4: wie een last onder bestuursdwang oplegt. De voorzitter alleen bij dreigend gevaar (art. 96), of als die bevoegdheid hem uitdrukkelijk is gegeven; gedeputeerde staten als zij volgens art. 60 lid 2 voorzien (art. 70 lid 1). -/
@[artikel "61" 1, artikel "61" 2, artikel "61" 3, artikel "61" 4, artikel "70" 1]
def bestuursdwangDoor (gsVoorzien noodbevoegdheid : Bool) : Voorziener := if gsVoorzien then .gedeputeerdeStaten else if noodbevoegdheid then .orgaan .voorzitter else .orgaan .dagelijksBestuur

/-- Art. 61 lid 4: kan de voorzitter met overgedragen bevoegdheden ook bestuursdwang toepassen, of machtigen tot binnentreden van een woning? Alleen als ook dat uitdrukkelijk is toegekend of overgedragen. -/
@[artikel "61" 4]
def art61_lid4_voorzitterBevoegd (bevoegdhedenOvergedragen uitdrukkelijkOokDit : Bool) : Bool := bevoegdhedenOvergedragen && uitdrukkelijkOokDit

/-- **Dreigt een dijk door te breken, dan kan de voorzitter alleen een last opleggen**; anders is dat het dagelijks bestuur, nooit het algemeen. -/
theorem bestuursdwang_wie (g n b u : Bool) : bestuursdwangDoor false true = .orgaan .voorzitter ∧ bestuursdwangDoor false false = .orgaan .dagelijksBestuur ∧ bestuursdwangDoor true n = .gedeputeerdeStaten ∧ bestuursdwangDoor g n ≠ .orgaan .algemeenBestuur ∧
    art61_lid4_voorzitterBevoegd b u = (b && u) := by cases g <;> cases n <;> cases b <;> cases u <;> decide

/-- Art. 68 en 70 lid 3: is iemand in een geschil over het dwangbevel (art. 438 Rv) onderhoudsplichtig? De legger bewijst het, behoudens tegenbewijs; staat hij er niet in, dan moet het waterschap het anders bewijzen. -/
@[artikel "68", artikel "70" 3]
def art68_onderhoudsplichtig (inLegger tegenbewijsGeleverd andersBewezen : Bool) : Bool := if inLegger then !tegenbewijsGeleverd else andersBewezen

vereist WetboekVanBurgerlijkeRechtsvordering art "438" voor art68_onderhoudsplichtig omdat "het executiegeschil"

/-- **Wie in de legger staat, moet zelf bewijzen dat hij de sloot niet hoeft te onderhouden.** -/
theorem art68_bewijslast (t a : Bool) : art68_onderhoudsplichtig true t a = !t ∧ art68_onderhoudsplichtig false t a = a := by cases t <;> cases a <;> decide

/-- Art. 70 lid 2 en 3: wat het waterschap op de overtreder kan verhalen van de kosten die gedeputeerde staten het in rekening brachten, met de aanmaningsvergoeding, rente en kosten van het dwangbevel (art. 4:119 Awb). -/
@[artikel "70" 2, artikel "70" 3]
def art70_verhaalbaar (kosten : List Nat) (aanmaningsvergoeding rente kostenDwangbevel : Nat) : Nat := Awb.art4_119_invorderbaar kosten aanmaningsvergoeding rente kostenDwangbevel

/-- Art. 70 lid 3: de artikelen van de Awb die dan gelden, naast art. 68. -/
@[artikel "70" 3]
def art70_awb : List String := ["4:116", "4:118", "4:119", "4:120", "4:121", "4:122", "4:123", "4:124", "5:10"]

/-- **Art. 70 noemt alles over het dwangbevel behalve de voorwaarde dat eerst is aangemaand** (art. 4:117 Awb). Voor zover de Awb uit zichzelf geldt, maakt dat niet uit. De overtreder betaalt uiteindelijk, niet het waterschap. -/
theorem art70_kosten (k a r d : Nat) : art70_verhaalbaar [k] a r d = Awb.art4_119_invorderbaar [k] a r d ∧ k ≤ art70_verhaalbaar [k] a r d ∧ "4:117" ∉ art70_awb ∧ art70_awb.length = 9 ∧ Awb.art5_10_lid2_dwangbevel true = true := by
  refine ⟨rfl, ?_, by decide, by decide, rfl⟩
  simp only [art70_verhaalbaar, Awb.art4_119_invorderbaar, List.sum_cons, List.sum_nil]; omega

/-! ## Art. 172: termijnen in verordeningen van het waterschap -/

/-- Art. 172: op termijnen in een verordening van het waterschap zijn art. 1–4 Algemene termijnenwet van toepassing, tenzij de verordening anders bepaalt. -/
@[artikel "172"]
def art172_atwVanToepassing (verordeningBepaaltAnders : Bool) (duur : AlgemeneTermijnenwet.Termijnduur) (onderwerp : AlgemeneTermijnenwet.Onderwerp) : Bool := !verordeningBepaaltAnders && !AlgemeneTermijnenwet.art4_uitgesloten duur onderwerp

/-- Twaalf weken schuiven op bij een feestdag, dertien weken en vierentwintig uur niet. -/
theorem art172_grenzen (d : AlgemeneTermijnenwet.Termijnduur) (o : AlgemeneTermijnenwet.Onderwerp) : art172_atwVanToepassing false (.weken 12) .overig = true ∧ art172_atwVanToepassing false (.weken 13) .overig = false ∧ art172_atwVanToepassing false (.uren 24) .overig = false ∧
    art172_atwVanToepassing true d o = false := ⟨by decide, by decide, by decide, by simp [art172_atwVanToepassing]⟩

end Wetgeving.Waterschapswet
