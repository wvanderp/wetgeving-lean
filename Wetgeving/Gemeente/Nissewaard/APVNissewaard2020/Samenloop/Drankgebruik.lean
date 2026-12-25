import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Overlast
import Wetgeving.Rijk.Alcoholwet.H01.Drinken
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.GezagEnOverig

/-!
# Waar mag je drinken? APV 2:48 naast de Alcoholwet en het Wetboek van Strafrecht

APV 2:48 geldt alleen vanaf achttien jaar en alleen in een aangewezen gebied. Voor wie jonger is, geldt art. 45 Alcoholwet, en dat in
heel Nederland. Wie kennelijk dronken op de openbare weg is, valt onder art. 430b Sr. Dit bestand legt de drie naast elkaar.

**Interpretatie:** een plaats die krachtens bestemming of vast gebruik openstaat voor het publiek (`openVoorPubliek`), is ook "voor
publiek toegankelijk" in de zin van art. 45 Alcoholwet. Dat geldt ook als zij een gebouw is.
-/

namespace Wetgeving.APVNissewaard2020.Samenloop

open Wetgeving.Alcoholwet

/-- Iemand die ergens drinkt of drank bij zich heeft. -/
structure Drinker where
  leeftijd : Nat
  plaats : H1.Plaats
  /-- Het gebied met een drankverbod waarin de plaats ligt; `none`: geen. -/
  gebied : Option DrankgebruikNissewaard.Gebied := none
  dag : Dag := peildatum.nr
  drank : Drank
  gebruikt : Bool := true
  /-- De fles of het blikje is open. -/
  open_ : Bool := true
  terras : Option (Ruimte × Ruimte) := none
  ontheffing35 : Option Art35_Ontheffing := none
  kennelijkDronken : Bool := false
  deriving DecidableEq, Repr

/-- De feiten voor APV 2:48. -/
def Drinker.apv2_48 (s : Drinker) : H2.Art2_48_Situatie where
  leeftijd := s.leeftijd
  plaats := s.plaats
  gebied := s.gebied
  dag := s.dag
  drank := s.drank
  gebruikt := s.gebruikt
  aangebrokenBijZich := s.open_
  terras := s.terras
  ontheffing35 := s.ontheffing35

/-- De regels die de drinker zelf kan overtreden. -/
inductive Drankverbod where
  | apv2_48
  | alcoholwet45
  | strafrecht430b
  deriving DecidableEq, Repr

/-- Welke regels overtreedt deze persoon? Een lege lijst betekent: van deze drie regels mag het. -/
def Drinker.overtreedt (s : Drinker) : List Drankverbod :=
  (if H2.art2_48_overtreding s.apv2_48 then [.apv2_48] else []) ++
  (if art45_lid1_verboden s.leeftijd ⟨s.plaats.openVoorPubliek, false⟩ s.drank then [.alcoholwet45] else []) ++
  (if WetboekVanStrafrecht.art430b_vervuld s.kennelijkDronken (decide (H1.art1_1_weg s.plaats)) then [.strafrecht430b] else [])

/-! ## Plaatsen -/

/-- Een straat of stoep: openbare plaats en openbare weg. -/
def straat : H1.Plaats :=
  { openVoorPubliek := true, wegvak := { onderdeel := some .wegOfPad, openVoorOpenbaarVerkeer := true } }
/-- Een gazon in een park: openbare plaats, geen weg. -/
def park : H1.Plaats := H1.voorbeeldPlantsoen
/-- Een woning. -/
def woning : H1.Plaats := { grondwet := { gebouw := true } }
/-- Een afgesloten tuin of balkon bij een woning. -/
def tuin : H1.Plaats := { grondwet := { beslotenPlaats := true } }
/-- Een gebouw waar iedereen in mag, zoals een winkelcentrum met dak. -/
def publiekGebouw : H1.Plaats := { openVoorPubliek := true, grondwet := { gebouw := true } }

/-! ## Wat de regels samen betekenen -/

/-- **In een aangewezen gebied mag niemand op straat drinken, van welke leeftijd ook.** De APV begint bij achttien en de Alcoholwet
stopt daar. Met een andere leeftijd in een van de twee zou er een gat ontstaan. -/
theorem gebied_geldtVoorIedereen (l : Nat) (g : DrankgebruikNissewaard.Gebied) (p : H1.Plaats) (d : Drank)
    (hp : H1.art1_1_openbarePlaats p) (hd : art1_alcoholhoudend d = true) :
    ({ leeftijd := l, plaats := p, gebied := some g, drank := d } : Drinker).overtreedt =
      [if 18 ≤ l then .apv2_48 else .alcoholwet45] := by
  have hdag : Kalender.datumVan peildatum.nr = peildatum := by decide +kernel
  have ho : p.openVoorPubliek = true := hp.1
  by_cases h : 18 ≤ l
  · have h' : ¬ l < 18 := by omega
    simp [Drinker.overtreedt, Drinker.apv2_48, H2.art2_48_overtreding, H2.art2_48_lid2a_terras, art35_geldt, hdag,
      DrankgebruikNissewaard.art1_peildatum, hp, hd, h, h', art45_lid1_verboden, WetboekVanStrafrecht.art430b_vervuld]
  · have h' : l < 18 := by omega
    simp [Drinker.overtreedt, Drinker.apv2_48, H2.art2_48_overtreding, hd, h, h', ho, art45_lid1_verboden,
      WetboekVanStrafrecht.art430b_vervuld]

/-- **Buiten de gebieden mag een volwassene op straat drinken**, elke drank en op elke openbare plek, zolang die niet kennelijk dronken is. -/
theorem buitenGebied_volwassen (s : Drinker) (hg : s.gebied = none) (hl : 18 ≤ s.leeftijd) (hk : s.kennelijkDronken = false) :
    s.overtreedt = [] := by
  have h' : ¬ s.leeftijd < 18 := by omega
  simp [Drinker.overtreedt, H2.art2_48_buitenGebied, Drinker.apv2_48, hg, h', hk, art45_lid1_verboden,
    WetboekVanStrafrecht.art430b_vervuld]

/-- **Op een plek die niet voor publiek openstaat, geldt geen van de drie regels**, ook niet midden in een aangewezen gebied, voor een
minderjarige of voor iemand die dronken is. -/
theorem prive_mag (s : Drinker) (hp : s.plaats.openVoorPubliek = false) (hw : ¬ H1.art1_1_weg s.plaats) :
    s.overtreedt = [] := by
  have : ¬ H1.art1_1_openbarePlaats s.plaats := fun h => by simp [h.1] at hp
  simp [Drinker.overtreedt, H2.art2_48_overtreding, Drinker.apv2_48, this, hp, hw, art45_lid1_verboden,
    WetboekVanStrafrecht.art430b_vervuld]

/-- **In een gebouw helpt APV 2:48 niet.** Een overdekt winkelcentrum of een stationshal is geen openbare plaats, ook niet als het in een
aangewezen gebied ligt. Voor een volwassene geldt daar dan geen van de drie regels; voor een minderjarige wel art. 45. -/
theorem gebouw_alleenMinderjarig (s : Drinker) (hg : s.plaats.grondwet.gebouw = true) (hp : s.plaats.openVoorPubliek = true)
    (hw : ¬ H1.art1_1_weg s.plaats) (hd : art1_alcoholhoudend s.drank = true) :
    s.overtreedt = if s.leeftijd < 18 then [.alcoholwet45] else [] := by
  have : ¬ H1.art1_1_openbarePlaats s.plaats := WetOpenbareManifestaties.art1_gebouw_geenOpenbarePlaats _ _ hg
  by_cases h : s.leeftijd < 18 <;>
    simp [Drinker.overtreedt, H2.art2_48_overtreding, Drinker.apv2_48, this, hp, hw, hd, h, art45_lid1_verboden,
      WetboekVanStrafrecht.art430b_vervuld]

/-- **Een dichte fles mag een volwassene overal bij zich hebben, een minderjarige nergens in het openbaar.** -/
theorem dichteFles (s : Drinker) (hu : s.gebruikt = false) (ho : s.open_ = false) (hk : s.kennelijkDronken = false)
    (hp : s.plaats.openVoorPubliek = true) (hd : art1_alcoholhoudend s.drank = true) :
    s.overtreedt = if s.leeftijd < 18 then [.alcoholwet45] else [] := by
  by_cases h : s.leeftijd < 18 <;>
    simp [Drinker.overtreedt, H2.art2_48_overtreding, Drinker.apv2_48, hu, ho, hk, hp, hd, h, art45_lid1_verboden,
      WetboekVanStrafrecht.art430b_vervuld]

end Wetgeving.APVNissewaard2020.Samenloop
