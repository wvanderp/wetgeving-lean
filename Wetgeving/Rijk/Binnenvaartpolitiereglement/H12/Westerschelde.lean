import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H03.StilliggendEnBijzonder
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H06.KunstwerkenSlechtZicht
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H04.MarifoonRadarAis

/-!
# Binnenvaartpolitiereglement, hoofdstuk 12: havens langs de Westerschelde

Bron en keuzes: zie `H01/Begrippen`. Art. 12.01: het hoofdstuk geldt alleen in de havens en
voorhavens die in open verbinding met de Westerschelde staan; een laad- of losplaats is een
haven.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-- Art. 12.02 lid 1 en 2: een zeegaand motorschip aan de kop van een sleep of dat assisteert, mag
in plaats van het gele licht van art. 3.09 lid 1 onder c een (wit) heklicht voeren; bij meer
motorschepen naast elkaar elk van de zeegaande. -/
@[artikel "12.02" 1]
def art12_02_lid1_hekVerlichting (zeegaand : Bool) : List Licht :=
  if zeegaand then [heklicht, { kleur := .geel, sterkte := .helder, boog := .hek }]
  else [{ kleur := .geel, sterkte := .helder, boog := .hek }]

/-- **Een zeeschip dat sleept, mag van achteren op een gewoon motorschip lijken.** Elk ander slepend schip toont precies het gele licht van art. 3.09 lid 1. -/
theorem art12_02_lid1_keuze (meer : Bool) :
    (art3_09_lid1 meer).nacht.filter (·.boog == .hek) = art12_02_lid1_hekVerlichting false ∧ heklicht ∈ art12_02_lid1_hekVerlichting true ∧
      heklicht ∉ art12_02_lid1_hekVerlichting false := by cases meer <;> decide

/-- Art. 12.02 lid 3–5: een gesleept zeegaand schip mag een (tweede) toplicht voeren; de gele
cilinder van art. 3.09 lid 1 en 2, de gele bol van lid 3 en de gele heklichten van een
geassisteerd duwstel (art. 3.10 lid 2) mogen, maar hoeven niet. -/
@[artikel "12.02"]
def art12_02_facultatief : List String :=
  ["toplicht gesleept zeeschip", "gele cilinder", "gele bol", "gele heklichten duwstel"]

/-- Art. 12.03: een veerboot over de Westerschelde die in dienst aan zijn aanlegplaats ligt, mag
de lichten van een varend schip blijven voeren. -/
@[artikel "12.03"]
def art12_03_magVarendeLichten (westerscheldeVeerdienst inDienst : Bool) : Bool :=
  westerscheldeVeerdienst && inDienst

/-- Voor een vrijvarende veerpont zegt art. 3.22 lid 2 al hetzelfde: in dienst mag het heklicht aan blijven, buiten dienst moet het uit. Art. 12.03 geldt ook voor schepen van een
veerdienst die geen veerpont zijn. -/
theorem art12_03_alsVeerpont (inDienst : Bool) : heklicht ∈ (art3_22 true inDienst true).nacht ↔ art12_03_magVarendeLichten true inDienst = true := by
  cases inDienst <;> decide

/-- Art. 12.04: een zeegaand schip met een goed functionerende radar mag radar gebruiken zonder
de goedgekeurde installatie en bochtaanwijzer en zonder radarpatenthouder van art. 4.06 lid 1. -/
@[artikel "12.04"]
def art12_04_radarToegestaan (v : Vaartuig) (f : Art4_06_Feiten) (radarWerkt : Bool) : Bool :=
  art4_06_radarToegestaan v f || (art1_01_A7_zeegaand v && radarWerkt)

/-- Art. 12.05 lid 1: niet uit een haven het vaarwater van de Westerschelde opvaren als een
schip dat dat vaarwater in gestrekte koers volgt koers of snelheid zou moeten wijzigen. Lid 2:
een tankschip met samengeperste, vloeibaar gemaakte of onder druk opgeloste gassen alleen met
toestemming. -/
@[artikel "12.05" 1]
def art12_05_overtreding (dwingtGestrektVarendeTotWijziging gastanker toestemming : Bool) :
    Bool :=
  dwingtGestrektVarendeTotWijziging || (gastanker && !toestemming)

/-- Toestemming geeft een gastanker geen voorrang: ook dan mag hij niemand op de Westerschelde dwingen uit te wijken (lid 2: "onverminderd het eerste lid"). -/
theorem art12_05_toestemming (dwingt gas : Bool) : art12_05_overtreding dwingt gas true = dwingt := by cases dwingt <;> cases gas <;> decide

/-- Art. 12.06: een zeegaand schip mag op radar varen zonder radarpatenthouder in de stuurhut (art. 6.32 lid 1). **Interpretatie:** alleen die persoon kan ontbreken; de tweede
persoon van art. 6.32 lid 1, die met het varen op radar op de hoogte is, blijft nodig. Andere lezing: art. 12.06 zet heel art. 6.32 lid 1 opzij. -/
@[artikel "12.06"]
def art12_06_bemanningOpRadar (zeegaand : Bool) (radarInStuurhut : Option Radarkwalificatie) (vaarbevoegdheidsbewijs tweedeInStuurhut : Bool) : Bool :=
  (zeegaand && tweedeInStuurhut) || art6_32_lid1_bemanning radarInStuurhut vaarbevoegdheidsbewijs tweedeInStuurhut false false false

/-- **Een zeeschip zonder radarpatent mag in de havens langs de Westerschelde toch op radar varen**, als de radar werkt (12.04) en er iemand in de stuurhut is die ermee om kan gaan
(12.06). Een binnenschip mag dat niet. -/
theorem art12_04_06_zonderPatent (v : Vaartuig) (f : Art4_06_Feiten) (h : art1_01_A7_zeegaand v = true) (bewijs tweede : Bool) :
    art12_04_radarToegestaan v f true = true ∧ art12_06_bemanningOpRadar true none bewijs tweede = tweede ∧ art12_06_bemanningOpRadar false none bewijs tweede = false := by
  cases tweede <;> simp [art12_04_radarToegestaan, h, art12_06_bemanningOpRadar, art6_32_lid1_bemanning]

/-- Art. 12.07: bij slecht zicht mag een gestopt schip zonder vaart door het water in plaats van
één lange stoot twee lange stoten met ongeveer twee seconden ertussen geven; bij art. 6.33 herhaald
met tussenpozen van ten hoogste twee minuten. -/
@[artikel "12.07"]
def art12_07_sein : List Stoot := [.lang, .lang]

/-- **Bijlage 6 kent dit sein niet.** Art. 12.07 voert een sein in dat niet in de lijst van geluidsseinen staat; wie het hoort, moet dit artikel kennen. -/
theorem art12_07_nietInBijlage6 (s : Geluidssein) : s.patroon ≠ art12_07_sein := by cases s <;> decide

/-- Bevinding: art. 12.07 lid 1 verwijst naar de lange stoot van "artikel 6.32, vierde lid". Die
staat in art. 6.32 lid 5 onder a; lid 4 gaat over het antwoord op een marifoonoproep. -/
theorem art12_07_tussenpoos : art6_33_maxTussenpoos true = 120 := rfl

end Wetgeving.Binnenvaartpolitiereglement
