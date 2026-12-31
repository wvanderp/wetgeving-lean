import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H01.Begrippen

/-!
# Binnenvaartpolitiereglement, art. 1.02–1.26: algemene bepalingen

Bron en keuzes: zie `Begrippen`. Art. 1.10 en 1.10a staan in `Scheepsbescheiden`. Art. 1.01a is vervallen; art. 1.16, 1.22 en 1.25 zijn "niet
overgenomen" (zij hebben een tegenhanger in het Rijnvaartpolitiereglement, maar niet in het BPR).

De verplichtingen zijn predicaten die `true` geven als de regel is nageleefd, of (bij verboden)
als er een overtreding is; de naam zegt welke van de twee.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-! ## Art. 1.02: schipper en verantwoordelijkheid -/

/-- Wie verantwoordelijk kan zijn voor de naleving. -/
inductive Verantwoordelijke where
  | schipper
  /-- Art. 1.03 lid 1 en 3. -/
  | bemanningslid
  /-- Art. 1.03 lid 2 en 3. -/
  | opvarende
  /-- Lid 5 onder a. -/
  | exploitant
  /-- Lid 5 onder b, met art. 7.08 lid 1. -/
  | wachtsman
  /-- Lid 5 onder b, met art. 7.08 lid 2. -/
  | toezichthouder
  /-- Lid 6: bij een stilliggend zeeschip onder beslag. -/
  | beslaglegger
  /-- Art. 8.04 en 8.05. -/
  | eigenaarOfHouder
  | bestuurder
  deriving DecidableEq, Repr

/-- Lid 1: een schip (behalve een duwbak) en een samenstel staan onder het gezag van een
schipper. Ook wie de leiding heeft over een drijvend voorwerp of drijvende inrichting is
schipper. -/
@[artikel "1.02" 1]
def art1_02_lid1_schipperVereist (v : Vaartuig) : Bool := !art1_01_A10_duwbak v

/-- Een verwijzing naar een artikel (of lid) van het reglement, zoals art. 1.02 lid 5 die
gebruikt. Het tweede getal is het lid; 0 staat voor het hele artikel. -/
structure Bepaling where
  artikel : String
  lid : Nat := 0
  deriving DecidableEq, Repr

/-- Lid 5 onder a: de bepalingen waarvoor de exploitant verantwoordelijk is als een stilliggend
schip geen schipper heeft. "3.20 tot en met 3.26" is uitgeschreven. Art. 5.01 lid 1 en 2 alleen
voor de tekens A.5, A.5.1, A.6 en A.7 (zie `art1_02_lid5a_tekens`). -/
@[artikel "1.02" 5]
def art1_02_lid5a : List Bepaling :=
  [⟨"1.02", 1⟩, ⟨"1.06", 0⟩, ⟨"1.07", 0⟩, ⟨"1.18", 0⟩, ⟨"2.01", 0⟩, ⟨"2.02", 0⟩,
   ⟨"3.01", 4⟩, ⟨"3.05", 0⟩, ⟨"3.06", 0⟩, ⟨"3.07", 0⟩,
   ⟨"3.20", 0⟩, ⟨"3.21", 0⟩, ⟨"3.22", 0⟩, ⟨"3.23", 0⟩, ⟨"3.24", 0⟩, ⟨"3.25", 0⟩, ⟨"3.26", 0⟩,
   ⟨"3.29", 0⟩, ⟨"3.31", 0⟩, ⟨"3.32", 0⟩, ⟨"3.33", 0⟩, ⟨"5.01", 1⟩, ⟨"5.01", 2⟩,
   ⟨"7.01", 1⟩, ⟨"7.01", 2⟩, ⟨"7.01", 3⟩, ⟨"7.02", 0⟩, ⟨"7.04", 3⟩, ⟨"7.08", 0⟩, ⟨"9.03", 0⟩]

/-- Lid 5 onder a: art. 5.01 alleen voor deze tekens van bijlage 7. -/
@[artikel "1.02" 5]
def art1_02_lid5a_tekens : List String := ["A.5", "A.5.1", "A.6", "A.7"]

/-- Lid 5 onder b: de bepalingen waarvoor de wachtsman (art. 7.08 lid 1) of de toezichthouder
(art. 7.08 lid 2) verantwoordelijk is. -/
@[artikel "1.02" 5]
def art1_02_lid5b : List Bepaling :=
  [⟨"1.12", 1⟩, ⟨"1.12", 2⟩, ⟨"1.13", 0⟩, ⟨"1.14", 0⟩, ⟨"1.15", 0⟩, ⟨"1.17", 0⟩,
   ⟨"3.01", 4⟩, ⟨"3.05", 0⟩, ⟨"3.06", 0⟩, ⟨"3.07", 0⟩,
   ⟨"3.20", 0⟩, ⟨"3.21", 0⟩, ⟨"3.22", 0⟩, ⟨"3.23", 0⟩, ⟨"3.24", 0⟩, ⟨"3.25", 0⟩, ⟨"3.26", 0⟩,
   ⟨"3.29", 0⟩, ⟨"3.31", 2⟩, ⟨"3.32", 2⟩, ⟨"3.33", 2⟩, ⟨"6.19", 2⟩, ⟨"6.31", 1⟩,
   ⟨"7.01", 3⟩, ⟨"7.01", 4⟩, ⟨"7.04", 3⟩, ⟨"7.09", 0⟩, ⟨"7.10", 0⟩, ⟨"7.11", 0⟩, ⟨"9.03", 2⟩]

/-- Lid 6: de bepalingen waarvoor de beslaglegger verantwoordelijk is bij een stilliggend
zeeschip onder beslag, voor zover schipper, exploitant, wachtsman of toezichthouder er niet in
kunnen voorzien. -/
@[artikel "1.02" 6]
def art1_02_lid6 : List Bepaling :=
  [⟨"3.01", 4⟩, ⟨"3.06", 0⟩, ⟨"3.20", 0⟩, ⟨"3.21", 0⟩, ⟨"3.26", 0⟩, ⟨"3.31", 0⟩, ⟨"3.32", 0⟩,
   ⟨"3.33", 0⟩, ⟨"4.04", 1⟩, ⟨"4.04", 2⟩, ⟨"7.01", 3⟩, ⟨"7.08", 0⟩]

/-- De situatie bij art. 1.02 lid 2, 5 en 6. -/
@[artikel "1.02"]
structure Art1_02_Situatie where
  heeftSchipper : Bool
  stilliggend : Bool
  zeeschipOnderBeslag : Bool := false
  /-- Lid 6: de anderen kunnen niet in de naleving voorzien. -/
  anderenKunnenNietVoorzien : Bool := false
  deriving DecidableEq, Repr

/-- De lijst noemt de bepaling: het lid zelf, of het artikel in zijn geheel. -/
def noemtBepaling (lijst : List Bepaling) (b : Bepaling) : Bool := lijst.contains b || lijst.contains { b with lid := 0 }

/-- Art. 1.02 lid 2, 5 en 6: wie verantwoordelijk is voor de naleving van een bepaling. Lid 2:
de schipper, tenzij de bepaling de naleving aan een ander opdraagt (die gevallen staan in de
artikelen zelf, zoals art. 1.03, 8.04 en 8.05). -/
@[artikel "1.02"]
def art1_02_verantwoordelijk (s : Art1_02_Situatie) (b : Bepaling) : List Verantwoordelijke :=
  if s.heeftSchipper then [.schipper]
  else if s.stilliggend then
    (if noemtBepaling art1_02_lid5a b then [.exploitant] else []) ++
    (if noemtBepaling art1_02_lid5b b then [.wachtsman, .toezichthouder] else []) ++
    (if s.zeeschipOnderBeslag && s.anderenKunnenNietVoorzien && noemtBepaling art1_02_lid6 b
      then [.beslaglegger] else [])
  else []

/-- Bevinding: voor art. 3.01 lid 4, 3.05–3.07, 3.20–3.26, 3.29, 7.01 lid 3 en 7.04 lid 3 zijn bij
een stilliggend schip zonder schipper zowel de exploitant (lid 5 onder a) als de wachtsman of
toezichthouder (lid 5 onder b) verantwoordelijk. Het reglement zegt niet hoe die
verantwoordelijkheid wordt verdeeld. -/
theorem art1_02_lid5_dubbel :
    art1_02_verantwoordelijk { heeftSchipper := false, stilliggend := true } ⟨"3.20", 0⟩ =
      [.exploitant, .wachtsman, .toezichthouder] := by decide

/-- Bevinding: art. 3.31 en 3.32 staan onder a in hun geheel en onder b alleen met lid 2; art.
9.03 onder a geheel en onder b alleen lid 2. Voor art. 3.31 lid 1 is alleen de exploitant
verantwoordelijk. -/
theorem art1_02_lid5_art3_31 :
    art1_02_verantwoordelijk { heeftSchipper := false, stilliggend := true } ⟨"3.31", 0⟩ =
      [.exploitant] := by decide

/-- **Het bord ophangen is voor de exploitant, het verlichten ook voor de wachtsman** (art. 3.31 lid 1 en 2). Lid 5 onder a noemt het hele artikel, dus elk lid ervan. -/
theorem art1_02_lid5_art3_31_leden :
    let s : Art1_02_Situatie := { heeftSchipper := false, stilliggend := true }
    art1_02_verantwoordelijk s ⟨"3.31", 1⟩ = [.exploitant] ∧
      art1_02_verantwoordelijk s ⟨"3.31", 2⟩ = [.exploitant, .wachtsman, .toezichthouder] := by decide

/-- **Een duwbak heeft geen schipper nodig, de duwboot wel** (lid 1). Dat geldt ook voor een zeeschipbak. -/
theorem art1_02_lid1_duwbak (v : Vaartuig) :
    (art1_01_A11_zeeschipbak v = true → art1_02_lid1_schipperVereist v = false) ∧
      (art1_01_A9_duwboot v = true → v.duwbak = false → art1_01_A2_motorschip v = true ∧ art1_02_lid1_schipperVereist v = true) := by
  refine ⟨fun h => ?_, fun h hb => ?_⟩
  · simp only [art1_01_A11_zeeschipbak, Bool.and_eq_true] at h
    simp [art1_02_lid1_schipperVereist, h.1]
  · simp only [art1_01_A9_duwboot, Bool.and_eq_true] at h
    simp [h.1, art1_02_lid1_schipperVereist, art1_01_A10_duwbak, hb]

/-- Bevinding: lid 5 regelt alleen het stilliggende schip zonder schipper. Bij een varend schip
zonder schipper (in strijd met lid 1 en 4) wijst het reglement niemand aan. -/
theorem art1_02_varendZonderSchipper (b : Bepaling) :
    art1_02_verantwoordelijk { heeftSchipper := false, stilliggend := false } b = [] := rfl

/-- Lid 3: de schipper van een schip in een samenstel volgt de aanwijzingen van de schipper van
het samenstel, en neemt ook zonder aanwijzing de door de omstandigheden geboden maatregelen. -/
@[artikel "1.02" 3]
def art1_02_lid3_nageleefd (aanwijzingGegeven aanwijzingOpgevolgd gebodenMaatregelen : Bool) :
    Bool :=
  (!aanwijzingGegeven || aanwijzingOpgevolgd) && gebodenMaatregelen

/-- Lid 4: de schipper is tijdens de vaart aan boord; bij een drijvend werktuig ook als het in
bedrijf is. -/
@[artikel "1.02" 4]
def art1_02_lid4_aanBoordVereist (varend drijvendWerktuigInBedrijf : Bool) : Bool :=
  varend || drijvendWerktuigInBedrijf

/-- **Doen wat de schipper van het samenstel zegt, is niet genoeg**: ook zonder aanwijzing neemt de schipper zelf de geboden maatregelen (lid 3). -/
theorem art1_02_lid3_zelfNadenken (gegeven gevolgd : Bool) :
    art1_02_lid3_nageleefd gegeven gevolgd false = false ∧ art1_02_lid3_nageleefd false gevolgd true = true := by cases gegeven <;> cases gevolgd <;> decide

/-- De schipper van een gemeerd schip mag van boord, behalve als het een drijvend werktuig in bedrijf is (lid 4). -/
theorem art1_02_lid4_gemeerd (v : Vaartuig) (inBedrijf : Bool) :
    art1_02_lid4_aanBoordVereist (art1_01_D4_varend .gemeerd) (art1_01_A12_drijvendWerktuig v && inBedrijf) = (v.drijvendWerktuig && inBedrijf) := rfl

/-! ## Art. 1.03: bemanning en opvarenden -/

/-- Lid 1 en 2: welke aanwijzingen van de schipper moeten worden opgevolgd. Een bemanningslid
volgt elke aanwijzing binnen de grenzen van de verantwoordelijkheid van de schipper; een andere
opvarende alleen aanwijzingen in het belang van de veiligheid van de scheepvaart of de goede
orde aan boord. -/
@[artikel "1.03"]
def art1_03_moetOpvolgen (wie : Verantwoordelijke)
    (binnenVerantwoordelijkheid veiligheidOfGoedeOrde : Bool) : Bool :=
  match wie with
  | .bemanningslid => binnenVerantwoordelijkheid
  | .opvarende => veiligheidOfGoedeOrde
  | _ => false

/-- Lid 3: wie tijdelijk zelfstandig koers en snelheid bepaalt, is ook verantwoordelijk. -/
@[artikel "1.03" 3]
def art1_03_lid3_ookVerantwoordelijk (wie : Verantwoordelijke) (bepaaltKoersEnSnelheid : Bool) :
    Bool :=
  (wie == .bemanningslid || wie == .opvarende) && bepaaltKoersEnSnelheid

/-- **Wie even stuurt, is ook zelf verantwoordelijk, maar blijft onder de schipper staan** (lid 3 naast lid 1 en 2). -/
theorem art1_03_sturendeOpvarende (wie : Verantwoordelijke) (h : art1_03_lid3_ookVerantwoordelijk wie true = true) :
    art1_03_moetOpvolgen wie true true = true := by cases wie <;> simp_all [art1_03_lid3_ookVerantwoordelijk, art1_03_moetOpvolgen]

/-! ## Art. 1.04 en 1.05: goed zeemanschap -/

/-- Art. 1.04 onder a–c: de te voorkomen gevolgen. -/
@[artikel "1.04"]
inductive Art1_04_Gevaar where
  | levenInGevaar
  | schadeAanSchepenVoorwerpenOeversOfWerken
  | veiligheidOfVlotVerloopScheepvaart
  deriving DecidableEq, Repr

/-- Art. 1.04: de schipper neemt alle voorzorgsmaatregelen die goed zeemanschap of de
omstandigheden gebieden, ook zonder uitdrukkelijk voorschrift. Welke dat zijn, is een open norm.
`geboden` zijn de geboden maatregelen, `genomen` de genomen. -/
@[artikel "1.04"]
def art1_04_nageleefd (geboden genomen : List String) : Bool :=
  geboden.all genomen.contains

/-- Art. 1.05: de schipper moet afwijken van het reglement als de veiligheid of goede orde van
de scheepvaart dat door bijzondere omstandigheden gebiedt. De afwijking is dan zelf de plicht:
naleving van de letter is in dat geval een overtreding. -/
@[artikel "1.05"]
def art1_05_afwijkenVerplicht (bijzondereOmstandigheden afwijkenGeboden : Bool) : Bool :=
  bijzondereOmstandigheden && afwijkenGeboden

/-! ## Art. 1.06 en 1.21: gebruik van de vaarweg en bijzondere transporten -/

/-- Art. 1.06: de kenmerken van schip of samenstel en van vaarweg en kunstwerken. De
verenigbaarheid is een oordeel; de maten zijn hulpmiddelen. -/
@[artikel "1.06"]
structure Art1_06_Feiten where
  lengte : Cm
  breedte : Cm
  hoogteBovenWater : Cm
  diepgang : Cm
  maxLengte : Cm
  maxBreedte : Cm
  doorvaarthoogte : Cm
  waterdiepte : Cm
  /-- Manoeuvreerbaarheid en snelheid verenigbaar met de karakteristiek (open norm). -/
  manoeuvreerbaarheidEnSnelheidVerenigbaar : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1.06: deelname aan de scheepvaart is toegestaan. **Interpretatie:** de afmetingen zijn
verenigbaar als ze de grenzen van vaarweg en kunstwerken niet overschrijden. -/
@[artikel "1.06"]
def art1_06_verenigbaar (f : Art1_06_Feiten) : Bool :=
  decide (f.lengte ≤ f.maxLengte) && decide (f.breedte ≤ f.maxBreedte) &&
    decide (f.hoogteBovenWater < f.doorvaarthoogte) && decide (f.diepgang < f.waterdiepte) &&
    f.manoeuvreerbaarheidEnSnelheidVerenigbaar

/-- Art. 1.21 lid 1: bijzonder transport. -/
@[artikel "1.21" 1]
def art1_21_lid1_bijzonderTransport (o : Object) (voldoetAan1_06 klaarblijkelijkOnschadelijk :
    Bool) : Bool :=
  match o with
  | .schip _ => !voldoetAan1_06
  | .drijvendVoorwerp | .drijvendeInrichting => !klaarblijkelijkOnschadelijk

/-- Art. 1.21 lid 2: een bijzonder transport vaart niet zonder vergunning van de bevoegde
autoriteit (met eventuele voorwaarden); lid 3: er is een schipper aangewezen. -/
@[artikel "1.21" 2]
def art1_21_toegestaan (bijzonder vergunning voorwaardenNageleefd schipperAangewezen : Bool) :
    Bool :=
  !bijzonder || (vergunning && voorwaardenNageleefd && schipperAangewezen)

/-- Een schip dat niet past (art. 1.06) mag met een vergunning voor een bijzonder transport toch
varen: art. 1.21 is de uitweg uit het verbod van art. 1.06. -/
theorem art1_21_uitweg (v : Vaartuig) :
    art1_21_toegestaan (art1_21_lid1_bijzonderTransport (.schip v) false false) true true true
      = true := rfl

/-- **Een schip dat niet past, vaart alleen met een vergunning; een schip dat past, heeft er geen nodig** (art. 1.06 en 1.21). -/
theorem art1_06_21_vergunning (f : Art1_06_Feiten) (v : Vaartuig) (x : Bool) :
    art1_21_toegestaan (art1_21_lid1_bijzonderTransport (.schip v) (art1_06_verenigbaar f) x) false true true = art1_06_verenigbaar f := by
  cases art1_06_verenigbaar f <;> rfl

/-- De maten mogen de vaarweg precies vullen, maar onder de kiel en boven de mast moet ruimte blijven. -/
theorem art1_06_grenzen :
    let f : Art1_06_Feiten := { lengte := 11000, breedte := 1140, hoogteBovenWater := 699, diepgang := 349, maxLengte := 11000, maxBreedte := 1140,
                                doorvaarthoogte := 700, waterdiepte := 350 }
    art1_06_verenigbaar f = true ∧ art1_06_verenigbaar { f with diepgang := 350 } = false ∧ art1_06_verenigbaar { f with hoogteBovenWater := 700 } = false ∧
      art1_06_verenigbaar { f with lengte := 11001 } = false ∧ art1_06_verenigbaar { f with breedte := 1141 } = false := by decide

/-! ## Art. 1.07: belading, uitzicht en passagiers -/

/-- Art. 1.07 lid 1–4: belading en vrij uitzicht. -/
@[artikel "1.07"]
structure Art1_07_Feiten where
  /-- Lid 1: het schip zinkt in tot over het vlak door de onderkant van de inzinkingsmerken. -/
  teDiepIngezonken : Bool
  /-- Lid 4: de wijze van belading brengt de stabiliteit in gevaar. -/
  stabiliteitInGevaar : Bool
  /-- Lid 4: de wijze van belading brengt de hechtheid van de romp in gevaar. -/
  rompInGevaar : Bool := false
  /-- Lid 2: de afstand vóór de boeg waarop lading of trim het vrije uitzicht beperkt. -/
  uitzichtBeperktTot : Meter
  /-- Lid 3 onder a–d: radar en camera's waarborgen het uitzicht van 350 tot 500 m, art. 6.32 lid 1 is nageleefd, radarantennes en camera's
  zitten aan de boeg en zijn erkend volgens art. 7.02 ES-TRIN. -/
  radarEnCameraVoorwaarden : Bool := false
  /-- Lid 2, derde volzin: het schip vaart door een brug of een sluis. -/
  doorBrugOfSluis : Bool := false
  /-- Lid 2, derde volzin: een periscoop met vlakke spiegels, een radarapparaat of een uitkijk in voortdurend contact met de stuurhut. -/
  hulpBijDoorvaart : Bool := false
  /-- Lid 2, tweede volzin: het directe uitzicht naar achteren is tijdens de vaart beperkt. -/
  achteruitzichtBeperkt : Bool := false
  /-- Lid 2, tweede volzin: een optisch hulpmiddel met een helder en onvertekend beeld. -/
  optischHulpmiddel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1.07 lid 2 en 3: tot welke afstand vóór de boeg het vrije uitzicht mag zijn beperkt. -/
@[artikel "1.07" 2, artikel "1.07" 3]
def art1_07_lid2_maxBeperking (f : Art1_07_Feiten) : Meter :=
  if f.radarEnCameraVoorwaarden then 500 else 350

/-- Art. 1.07 lid 2 en 3: het uitzicht naar voren en naar achteren voldoet. **Interpretatie:** dat gebrek aan uitzicht naar achteren "mag" worden
gecompenseerd, betekent dat het anders niet voldoet. -/
@[artikel "1.07" 2, artikel "1.07" 3]
def art1_07_uitzichtVoldoet (f : Art1_07_Feiten) : Bool :=
  (decide (f.uitzichtBeperktTot ≤ art1_07_lid2_maxBeperking f) || (f.doorBrugOfSluis && f.hulpBijDoorvaart)) &&
    (!f.achteruitzichtBeperkt || f.optischHulpmiddel)

/-- Art. 1.07 lid 1–4: belading en uitzicht zijn in orde. -/
@[artikel "1.07"]
def art1_07_toegestaan (f : Art1_07_Feiten) : Bool :=
  !f.teDiepIngezonken && !f.stabiliteitInGevaar && !f.rompInGevaar && art1_07_uitzichtVoldoet f

/-- **Hoog beladen onder een brug door mag met een uitkijk, verder varen niet.** Beperken de containers het uitzicht tot meer dan 500 m, dan is alleen
de doorvaart van een brug of sluis toegestaan, met een periscoop, radar of uitkijk. Camera's aan de boeg helpen dan niet meer. -/
theorem art1_07_alleenDoorvaart (f : Art1_07_Feiten) (h : 500 < f.uitzichtBeperktTot) (ht : art1_07_toegestaan f = true) :
    f.doorBrugOfSluis = true ∧ f.hulpBijDoorvaart = true := by
  have hm : art1_07_lid2_maxBeperking f ≤ 500 := by unfold art1_07_lid2_maxBeperking; split <;> decide
  have hn : ¬ f.uitzichtBeperktTot ≤ art1_07_lid2_maxBeperking f := Nat.not_le.mpr (Nat.lt_of_le_of_lt hm h)
  simp only [art1_07_toegestaan, art1_07_uitzichtVoldoet, Bool.and_eq_true, hn, decide_false, Bool.false_or] at ht
  exact ht.2.1

/-- Art. 1.07 lid 5: containers aan boord. -/
@[artikel "1.07" 5]
structure Containerlading where
  /-- Het aantal rijen containers dat het schip in de breedte kan laden. -/
  rijenInBreedte : Nat
  /-- Het aantal lagen containers, geteld vanaf de laadruimbodem. -/
  lagen : Nat
  /-- Onder b: uitsluitend met containers geladen. -/
  alleenContainers : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1.07 lid 5, laatste volzin, onder a en b: geen stabiliteitscontrole nodig. -/
@[artikel "1.07" 5]
def art1_07_lid5_vrijgesteld (c : Containerlading) : Bool :=
  (decide (c.rijenInBreedte ≤ 3) && decide (c.lagen ≤ 1)) ||
    (decide (4 ≤ c.rijenInBreedte) && c.alleenContainers && decide (c.lagen ≤ 2))

/-- Art. 1.07 lid 5: de stabiliteitscontrole vóór het laden en lossen en vóór vertrek, en de papieren aan boord. -/
@[artikel "1.07" 5]
structure Stabiliteitscontrole where
  voorLadenEnLossen : Bool
  voorVertrek : Bool
  /-- Het resultaat van de controle en het actuele stuwplan zijn aan boord te raadplegen. -/
  resultaatEnStuwplan : Bool
  deriving DecidableEq, Repr

/-- Art. 1.07 lid 5: de schipper van een schip met containers voldoet. De stabiliteitsbescheiden van art. 27.01 ES-TRIN horen altijd aan boord, ook als
de controle niet hoeft. -/
@[artikel "1.07" 5]
def art1_07_lid5_nageleefd (c : Containerlading) (controle : Option Stabiliteitscontrole) (stabiliteitsbescheiden : Bool) : Bool :=
  stabiliteitsbescheiden &&
    (art1_07_lid5_vrijgesteld c || controle.any fun s => s.voorLadenEnLossen && s.voorVertrek && s.resultaatEnStuwplan)

/-- **Drie lagen containers: altijd controleren.** Hoe breed het schip ook is, vanaf de derde laag kan de schipper niet zonder controle vertrekken. Voor
een smal schip (hooguit drie rijen) geldt dat al vanaf de tweede. Tot 17 juni 2026 hing dit af van de breedte in meters en mocht een breed schip met
drie lagen en drie rijen zonder. -/
theorem art1_07_lid5_derdeLaag (c : Containerlading) (b : Bool) (h : 3 ≤ c.lagen ∨ (c.rijenInBreedte ≤ 3 ∧ 2 ≤ c.lagen)) :
    art1_07_lid5_nageleefd c none b = false := by
  have : art1_07_lid5_vrijgesteld c = false := by
    simp only [art1_07_lid5_vrijgesteld, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    constructor
    · omega
    · rcases h with h | h
      · right; omega
      · left; left; omega
  simp [art1_07_lid5_nageleefd, this]

/-- Twee lagen containers op een schip dat vier rijen kan laden: geen controle nodig. Ligt er ook andere lading, dan wel. -/
theorem art1_07_lid5_andereLading :
    art1_07_lid5_nageleefd ⟨4, 2, true⟩ none true = true ∧ art1_07_lid5_nageleefd ⟨4, 2, false⟩ none true = false := by decide

/-- Art. 1.07 lid 6: het aantal mensen aan boord. Het toegestane aantal passagiers bepaalt de bevoegde autoriteit; op een snel schip is er voor iedereen
een zitplaats. -/
@[artikel "1.07" 6]
def art1_07_lid6_toegestaan (v : Vaartuig) (passagiers personen zitplaatsen : Nat) : Bool :=
  decide (passagiers ≤ v.toegestanePassagiers) && (!art1_01_A5_snelSchip v || decide (personen ≤ zitplaatsen))

/-- Op de snelle passagiersboot van art. 1.01 telt ook de bemanning mee voor de zitplaatsen: 13 passagiers en een schipper passen niet op 13
stoelen. -/
theorem art1_07_lid6_bemanningTeltMee :
    art1_07_lid6_toegestaan voorbeeldPassagiersspeedboot 13 13 13 = true ∧
      art1_07_lid6_toegestaan voorbeeldPassagiersspeedboot 13 14 13 = false := by decide

/-! ## Art. 1.08: reddingsvesten -/

/-- Art. 1.08 lid 1 onder a–d: wanneer de opvarenden van een schip voor bedrijfsmatig vervoer
(art. 1 lid 1 Binnenvaartwet) een reddingsvest moeten dragen. Het vest voldoet aan art. 13.08 lid 2 en 3 ES-TRIN. -/
@[artikel "1.08" 1]
structure Art1_08_Situatie where
  bedrijfsmatigVervoer : Bool
  vanOfAanBoordMetValgevaar : Bool := false
  inBijboot : Bool := false
  werkzaamhedenBuitenBoord : Bool := false
  aanDekOfInGangboord : Bool := false
  /-- Onder d: verschansing van ten minste 90 cm. -/
  verschansingCm : Cm := 0
  relingDoorlopend : Bool := false
  deriving DecidableEq, Repr

@[artikel "1.08" 1]
def art1_08_lid1_reddingsvestVerplicht (s : Art1_08_Situatie) : Bool :=
  s.bedrijfsmatigVervoer &&
    (s.vanOfAanBoordMetValgevaar || s.inBijboot || s.werkzaamhedenBuitenBoord ||
      (s.aanDekOfInGangboord && !(decide (90 ≤ s.verschansingCm) || s.relingDoorlopend)))

/-- Art. 1.08 lid 2: werkzaamheden buiten boord alleen bij een stilliggend schip en als van de
overige scheepvaart geen gevaar is te verwachten. -/
@[artikel "1.08" 2]
def art1_08_lid2_toegestaan (t : Toestand) (geenGevaarVanScheepvaart : Bool) : Bool :=
  art1_01_D3_stilliggend t && geenGevaarVanScheepvaart

/-- Bevinding: lid 1 onder d leest "indien verschansingen ... niet aanwezig zijn **of** relingen
niet doorlopend zijn geplaatst". Letterlijk moet het vest al worden gedragen als één van beide
ontbreekt, ook als het andere er is. Het model leest het als één beveiliging: een verschansing
van 90 cm of een doorlopende reling volstaat. -/
example : art1_08_lid1_reddingsvestVerplicht
    { bedrijfsmatigVervoer := true, aanDekOfInGangboord := true,
      verschansingCm := 100 } = false := rfl

/-- **Buiten boord werken mag nooit op een varend of vastgevaren schip, en bij bedrijfsmatig vervoer altijd met een vest aan** (lid 1 onder c en lid 2), ook achter een
hoge verschansing. -/
theorem art1_08_buitenBoord (s : Art1_08_Situatie) (g : Bool) (hb : s.bedrijfsmatigVervoer = true) (hw : s.werkzaamhedenBuitenBoord = true) :
    art1_08_lid1_reddingsvestVerplicht s = true ∧ art1_08_lid2_toegestaan .varend g = false ∧ art1_08_lid2_toegestaan .vastgevaren g = false ∧
      art1_08_lid2_toegestaan .gemeerd g = g := by
  simp [art1_08_lid1_reddingsvestVerplicht, hb, hw, art1_08_lid2_toegestaan, art1_01_D3_stilliggend]

/-! ## Art. 1.09: sturen van een schip -/

/-- Art. 1.09 lid 1: de minimumleeftijd voor het sturen. `none`: geen minimumleeftijd. -/
@[artikel "1.09" 1]
def art1_09_lid1_minimumleeftijd (v : Vaartuig) : Option Nat :=
  let kleinOpenLangzaam := art1_01_A4_kleinSchip v && art1_01_A2_motorschip v && v.open_ &&
    decide (v.lengte < 700) && decide (v.maximumSnelheid ≤ kmPerUur 13)
  if art1_01_A17_snelleMotorboot v then some 18
  else if art1_01_A3_grootSchip v then some 16
  else if kleinOpenLangzaam then some 12
  else if art1_01_A2_motorschip v then some 16
  else if art1_01_A15_zeilschip v && decide (700 ≤ v.lengte) then some 16
  else none

/-- Art. 1.09 lid 1 en 2: de leeftijd van de stuurman voldoet. Lid 2: de bevoegde autoriteit
kan voor wedstrijden met snelle motorboten (en de oefening daarvoor in verenigingsverband)
ontheffing van de 18 jaar verlenen. -/
@[artikel "1.09"]
def art1_09_leeftijdVoldoet (v : Vaartuig) (leeftijd : Nat) (ontheffingLid2 : Bool) : Bool :=
  match art1_09_lid1_minimumleeftijd v with
  | none => true
  | some m => decide (m ≤ leeftijd) || (art1_01_A17_snelleMotorboot v && ontheffingLid2)

/-- Een kano van 5 m en een zeilbootje van 5 m kennen geen minimumleeftijd. -/
example : art1_09_lid1_minimumleeftijd { lengte := 500, voortbeweging := .spierkracht } = none :=
  rfl
example : art1_09_lid1_minimumleeftijd { lengte := 500, voortbeweging := .zeil } = none := rfl

/-- Een open sloep van 6,5 m die 12 km per uur haalt: vanaf 12 jaar. -/
example : art1_09_lid1_minimumleeftijd
    { lengte := 650, voortbeweging := .motor, open_ := true, maximumSnelheid := kmPerUur 12 } =
      some 12 := rfl

/-- Bevinding: dezelfde sloep met een kajuit valt niet onder lid 1 onder c (alleen "open"
motorschepen) en vraagt 16 jaar, ook al is hij even langzaam en even klein. -/
example : art1_09_lid1_minimumleeftijd
    { lengte := 650, voortbeweging := .motor, maximumSnelheid := kmPerUur 12 } = some 16 := rfl

/-- Bevinding: lid 1 onder b eist 16 jaar voor elk groot schip. Een roeiboot van 6 m met 13
toegestane passagiers is een passagiersschip en dus groot (art. 1.01 A.4 onder b): ook die mag
pas vanaf 16 jaar worden gestuurd, terwijl een even grote gewone roeiboot geen leeftijdsgrens
kent. -/
example : art1_09_lid1_minimumleeftijd
    { lengte := 600, voortbeweging := .spierkracht, toegestanePassagiers := 13 } = some 16 := rfl

/-- Iemand in de stuurhut van een snel schip. -/
@[artikel "1.09" 3]
structure Snelschipper where
  vaarbevoegdheidsbewijs : Bool
  radar : Option Radarkwalificatie
  deriving DecidableEq, Repr

/-- Art. 1.09 lid 3: houder van het vaarbevoegdheidsbewijs "alsmede van het radarpatent". Letterlijk gelezen telt de specifieke vergunning van art.
4.06 en 6.32 niet mee. -/
@[artikel "1.09" 3]
def art1_09_lid3_bevoegd (p : Snelschipper) : Bool := p.vaarbevoegdheidsbewijs && p.radar == some .radarpatent

/-- Art. 1.09 lid 3: bemanning van een snel schip: wie aan het roer staat en, tijdens het snel varen, een tweede bevoegde in de stuurhut. -/
@[artikel "1.09" 3]
def art1_09_lid3_nageleefd (v : Vaartuig) (roer : Snelschipper) (tweede : Option Snelschipper) (snelVarend : Bool) : Bool :=
  !art1_01_A5_snelSchip v || (art1_09_lid3_bevoegd roer && (!snelVarend || tweede.any art1_09_lid3_bevoegd))

/-- Art. 1.09 lid 4: degene die stuurt kan inlichtingen en aanwijzingen vernemen en geven, heeft
voldoende vrij uitzicht (of een optisch hulpmiddel of uitkijk ter compensatie) en kan
geluidsseinen horen; bij bijzondere omstandigheden is er een uitkijk of luisterpost. Bij varen op
radar geldt de eis van uitzicht niet (art. 6.32 lid 2). -/
@[artikel "1.09" 4]
def art1_09_lid4_nageleefd (communicatie vrijUitzicht compensatie geluidHoorbaar
    bijzondereOmstandigheden uitkijkAanwezig opRadar : Bool) : Bool :=
  communicatie && (opRadar || vrijUitzicht || compensatie) && geluidHoorbaar &&
    (!bijzondereOmstandigheden || uitkijkAanwezig)

/-- **Op radar hoeft de stuurman niets te zien, maar wel te horen** (lid 4 naast art. 6.32 lid 2). -/
theorem art1_09_lid4_radar (uitkijk : Bool) :
    art1_09_lid4_nageleefd true false false true false uitkijk true = true ∧ art1_09_lid4_nageleefd true false false true false uitkijk false = false ∧
      art1_09_lid4_nageleefd true true true false false uitkijk true = false := by cases uitkijk <;> decide

/-- **Een zeilplank korter dan 7 m kent geen minimumleeftijd.** De grens van 20 km per uur (art. 1.01 onder A.17) gaat over varen met een motor; een plank zonder motor blijft daar
altijd onder, hoe hard het ook waait. -/
theorem art1_09_zeilplank (v : Vaartuig) (h : art1_01_A16_zeilplank v = true) (hl : v.lengte < 700) (hs : v.maximumSnelheid ≤ kmPerUur 20) :
    art1_09_lid1_minimumleeftijd v = none := by
  simp only [art1_01_A16_zeilplank, art1_01_A15_zeilschip, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hk, hz⟩, -⟩ := h
  have h1 : ¬ kmPerUur 20 < v.maximumSnelheid := Nat.not_lt.2 hs
  have h2 : ¬ 700 ≤ v.lengte := Nat.not_le.2 hl
  simp [art1_09_lid1_minimumleeftijd, art1_01_A17_snelleMotorboot, art1_01_A3_grootSchip, art1_01_A2_motorschip, art1_01_A15_zeilschip, hk, hz, h1, h2]

/-! ## Art. 1.11: reglement aan boord -/

/-- Art. 1.11: een bijgewerkt (eventueel elektronisch) exemplaar van het BPR aan boord. Lid 2:
niet voor een groot schip zonder bemanningsverblijf of een klein open schip. -/
@[artikel "1.11"]
def art1_11_reglementVereist (v : Vaartuig) (bemanningsverblijf : Bool) : Bool :=
  !(art1_01_A3_grootSchip v && !bemanningsverblijf) && !(art1_01_A4_kleinSchip v && v.open_)

/-- Bij een klein schip telt alleen of het open is; een verblijf voor bemanning speelt alleen bij een groot schip (lid 2). -/
theorem art1_11_kleinSchip (v : Vaartuig) (b : Bool) (h : art1_01_A4_kleinSchip v = true) : art1_11_reglementVereist v b = !v.open_ := by
  simp [art1_11_reglementVereist, art1_01_A3_grootSchip, h]

/-! ## Art. 1.12–1.18: voorwerpen, verkeerstekens, kunstwerken, ongevallen -/

/-- De meldplichten van art. 1.12 lid 3 en 4, 1.13 lid 2 en 3, 1.14, 1.15 lid 2, 1.17 lid 1 en
7.02 lid 3: aan "de dichtstbijzijnde bevoegde autoriteit". -/
inductive Meldplicht where
  /-- 1.12 lid 3: verlies van een voorwerp dat de scheepvaart kan belemmeren, met de plaats. -/
  | verlorenVoorwerp
  /-- 1.12 lid 4: aangetroffen hindernis, met de plaats. -/
  | hindernis
  /-- 1.13 lid 2: een verkeersteken verplaatst of beschadigd. -/
  | verkeerstekenBeschadigd
  /-- 1.13 lid 3: een verkeersteken in het ongerede of beschadigd (ongeacht door wie). -/
  | verkeerstekenInOngerede
  /-- 1.14: een kunstwerk beschadigd. -/
  | kunstwerkBeschadigd
  /-- 1.15 lid 2: voorwerpen of stoffen bij ongeluk te water geraakt of dreigen te geraken, met
  aard en plaats. -/
  | stoffenTeWater
  /-- 1.17 lid 1: vastgevaren of gezonken. -/
  | vastgevarenOfGezonken
  /-- 7.02 lid 3: noodgedwongen ligplaats waar dat verboden is. -/
  | noodgedwongenLigplaats
  deriving DecidableEq, Repr

/-- De termijn van de melding: "onverwijld", behalve bij art. 1.17 ("zo spoedig mogelijk"). -/
def Meldplicht.onverwijld : Meldplicht → Bool
  | .vastgevarenOfGezonken => false
  | _ => true

/-- Art. 1.12 lid 1: uitstekende voorwerpen zijn verboden, tenzij ze geen hinder of gevaar voor
de scheepvaart en geen schade aan schepen of kunstwerken kunnen veroorzaken. -/
@[artikel "1.12" 1]
def art1_12_lid1_overtreding (uitsteken kanHinderGevaarOfSchade : Bool) : Bool :=
  uitsteken && kanHinderGevaarOfSchade

/-- Art. 1.12 lid 2: een niet gebruikt anker is geheel voorgehaald; met een klipanker voorop
moet het stokanker binnen boord zijn. -/
@[artikel "1.12" 2]
def art1_12_lid2_nageleefd (ankerInGebruik ankerVoorgehaald klipankerVoorop stokankerBinnen :
    Bool) : Bool :=
  ankerInGebruik || (ankerVoorgehaald && (!klipankerVoorop || stokankerBinnen))

/-- Een klipanker voorop eist meer: alleen voorhalen is dan niet genoeg (lid 2). -/
theorem art1_12_lid2_klipanker : art1_12_lid2_nageleefd false true false false = true ∧ art1_12_lid2_nageleefd false true true false = false ∧
    art1_12_lid2_nageleefd true false true false = true := by decide

/-- Art. 1.13 lid 1: verkeerstekens niet gebruiken om te meren of te verhalen, niet beschadigen
en niet ongeschikt maken. -/
@[artikel "1.13" 1]
def art1_13_lid1_overtreding (meren verhalen beschadigen ongeschiktMaken : Bool) : Bool :=
  meren || verhalen || beschadigen || ongeschiktMaken

/-- Art. 1.15 lid 1: verboden voorwerpen of stoffen die de veiligheid van de scheepvaart in
gevaar kunnen brengen te water te doen geraken, vanaf een schip, drijvend voorwerp of drijvende
inrichting. -/
@[artikel "1.15" 1]
def art1_15_lid1_overtreding (vanafObject teWaterGedaan kanScheepvaartBrengenInGevaar : Bool) :
    Bool :=
  vanafObject && teWaterGedaan && kanScheepvaartBrengenInGevaar

/-- Art. 1.17 lid 1: na vastvaren of zinken blijft de schipper (of een aangewezen bemanningslid)
aan boord of in de buurt tot de bevoegde autoriteit toestaat te vertrekken. Lid 2: naderende
schepen laten waarschuwen, tenzij klaarblijkelijk onnodig (naast de tekens van art. 3.25). -/
@[artikel "1.17" 1]
def art1_17_nageleefd (gemeld blijftInDeBuurt verlof waarschuwing klaarblijkelijkOnnodig :
    Bool) : Bool :=
  gemeld && (blijftInDeBuurt || verlof) && (waarschuwing || klaarblijkelijkOnnodig)

/-- Art. 1.18: wie het vaarwater (dreigt te) versperren door vastvaren, zinken of een verloren
voorwerp, of wiens schip dreigt te zinken of onmanoeuvreerbaar wordt, neemt de nodige maatregelen
om het vaarwater zo spoedig mogelijk vrij te maken. -/
@[artikel "1.18"]
def art1_18_plicht (versperring dreigtTeZinkenOfOnmanoeuvreerbaar : Bool) : Bool :=
  versperring || dreigtTeZinkenOfOnmanoeuvreerbaar

/-- **Vrijmaken moet al bij dreiging, melden pas als het schip vastzit of gezonken is** (art. 1.18 lid 2 naast 1.17 lid 1). Zit het vast, dan komt melden altijd eerst:
toestemming om weg te gaan en waarschuwen vervangen dat niet. -/
theorem art1_17_18_dreiging (blijft verlof waarschuwt onnodig : Bool) :
    art1_18_plicht false true = true ∧ art1_17_nageleefd false blijft verlof waarschuwt onnodig = false ∧
      art1_17_nageleefd true false verlof true onnodig = verlof := by
  cases blijft <;> cases verlof <;> cases waarschuwt <;> cases onnodig <;> decide

/-! ## Art. 1.19 en 1.20: verkeersaanwijzingen en medewerking -/

/-- Art. 1.19: de schipper geeft gevolg aan een verkeersaanwijzing. -/
@[artikel "1.19"]
def art1_19_overtreding (aanwijzingGegeven opgevolgd : Bool) : Bool :=
  aanwijzingGegeven && !opgevolgd

/-- Art. 1.20: de schipper verleent de bevoegde autoriteit de nodige medewerking, met name
door het onmiddellijk aan boord komen te vergemakkelijken. -/
@[artikel "1.20"]
def art1_20_overtreding (medewerkingGevraagd medewerkingVerleend : Bool) : Bool :=
  medewerkingGevraagd && !medewerkingVerleend

/-! ## Art. 1.23: evenementen -/

/-- Art. 1.23 lid 1: de gebeurtenissen met meldplicht. -/
@[artikel "1.23" 1]
inductive Gebeurtenis where
  /-- Sportevenement, festiviteit of ander evenement met een of meer schepen of drijvende
  voorwerpen. -/
  | evenementMetSchepen
  | tewaterlating
  | proefvaart
  | werkzaamhedenOpVaarweg
  /-- Sinds 2025: een praktijktest met vergaand geautomatiseerd varen (art. 1.01 onder D.16). -/
  | praktijktestGeautomatiseerd
  /-- Lid 3: evenement met personen (anders dan op een schip) te water. -/
  | evenementMetPersonenTeWater
  deriving DecidableEq, Repr

/-- Feiten bij art. 1.23. -/
@[artikel "1.23"]
structure Art1_23_Feiten where
  gebeurtenis : Gebeurtenis
  tijdigGemeld : Bool
  toestemming : Bool
  voorschriftenNageleefd : Bool := true
  /-- Lid 2: kan de veiligheid of het vlotte verloop van de scheepvaart in gevaar brengen. -/
  kanScheepvaartInGevaarBrengen : Bool
  /-- Lid 3: hinder of gevaar voor het scheepvaartverkeer kan ontstaan. -/
  kanHinderOfGevaar : Bool
  deriving DecidableEq, Repr

/-- Art. 1.23 lid 1–3: overtreding. -/
@[artikel "1.23"]
def art1_23_overtreding (f : Art1_23_Feiten) : Bool :=
  match f.gebeurtenis with
  | .evenementMetPersonenTeWater =>
      f.kanHinderOfGevaar && !(f.toestemming && f.voorschriftenNageleefd)
  | _ =>
      !f.tijdigGemeld ||
        (f.kanScheepvaartInGevaarBrengen && !(f.toestemming && f.voorschriftenNageleefd))

/-- Bevinding: lid 3 kent geen meldplicht. Een zwemwedstrijd die geen hinder of gevaar kan
veroorzaken hoeft niet te worden gemeld; een roeiwedstrijd (lid 1) altijd. -/
@[artikel "1.23"]
def art1_23_zwemwedstrijd : Art1_23_Feiten :=
  { gebeurtenis := .evenementMetPersonenTeWater, tijdigGemeld := false, toestemming := false,
    kanScheepvaartInGevaarBrengen := false, kanHinderOfGevaar := false }

theorem art1_23_zwemwedstrijdZonderMelding :
    art1_23_overtreding art1_23_zwemwedstrijd = false ∧
      art1_23_overtreding { art1_23_zwemwedstrijd with gebeurtenis := .evenementMetSchepen } =
        true := ⟨rfl, rfl⟩

/-- **Een test met een zelfvarend schip moet altijd worden gemeld**, ook als er geen gevaar is; is dat er wel, dan is ook toestemming nodig. -/
theorem art1_23_praktijktest (f : Art1_23_Feiten) (h : f.gebeurtenis = .praktijktestGeautomatiseerd) (ho : art1_23_overtreding f = false) :
    f.tijdigGemeld = true ∧ (f.kanScheepvaartInGevaarBrengen = true → f.toestemming = true) := by
  simp only [art1_23_overtreding, h, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_false_iff] at ho
  refine ⟨ho.1, fun hg => ?_⟩
  rcases ho.2 with h2 | h2
  · simp [hg] at h2
  · simp only [Bool.and_eq_true] at h2; exact h2.1

/-! ## Art. 1.24: handhavingsdiensten en hulpdiensten -/

/-- Art. 1.24: de schepen die mogen afwijken. -/
@[artikel "1.24"]
inductive Hulpdienst where
  | handhaving | brandweer
  /-- Reddingsvaartuig betrokken bij een reddingsoperatie. -/
  | redding
  deriving DecidableEq, Repr

/-- Art. 1.24: afwijken van het reglement mag voor zover nodig voor de taak, maar art. 1.04 en
1.05 blijven gelden. -/
@[artikel "1.24"]
def art1_24_afwijkingToegestaan (_ : Hulpdienst) (bepaling : Bepaling) (nodigVoorTaak : Bool) :
    Bool :=
  nodigVoorTaak && bepaling.artikel != "1.04" && bepaling.artikel != "1.05"

/-- **Een gewoon schip moet soms afwijken, een hulpdienst mag het vaker, maar niet van goed zeemanschap** (art. 1.05 naast 1.24). Een geboden maatregel overslaan is
altijd een overtreding van art. 1.04. -/
theorem art1_05_24_afwijken (h : Hulpdienst) (maatregel : String) :
    art1_05_afwijkenVerplicht true true = true ∧ art1_24_afwijkingToegestaan h ⟨"6.28", 5⟩ true = true ∧
      art1_24_afwijkingToegestaan h ⟨"1.05", 0⟩ true = false ∧ art1_04_nageleefd [maatregel] [] = false := by
  simp [art1_05_afwijkenVerplicht, art1_24_afwijkingToegestaan, art1_04_nageleefd]

/-- Bevinding: art. 1.24 spreekt van "de voorschriften van dit besluit" waar het reglement is
bedoeld (het Vaststellingsbesluit is het besluit). -/
theorem art1_24_zeemanschapBlijft (h : Hulpdienst) :
    art1_24_afwijkingToegestaan h ⟨"1.04", 0⟩ true = false := rfl

/-! ## Art. 1.26: ontheffing voor vergaand geautomatiseerd varen -/

/-- Art. 1.26 lid 1: de bepalingen waarvan ontheffing mogelijk is. Lid 0 is het hele artikel. -/
@[artikel "1.26" 1]
def art1_26_bepalingen : List Bepaling :=
  [⟨"1.02", 4⟩, ⟨"1.07", 2⟩, ⟨"1.07", 3⟩, ⟨"1.09", 1⟩, ⟨"1.09", 3⟩, ⟨"1.09", 4⟩, ⟨"1.10", 0⟩, ⟨"1.11", 0⟩, ⟨"1.20", 0⟩, ⟨"3.13", 0⟩,
   ⟨"3.25", 0⟩, ⟨"4.05", 1⟩, ⟨"4.05", 3⟩, ⟨"4.05", 4⟩, ⟨"4.05", 8⟩, ⟨"4.06", 1⟩, ⟨"4.06", 2⟩, ⟨"4.07", 4⟩, ⟨"4.07", 5⟩, ⟨"4.07", 7⟩,
   ⟨"6.19", 2⟩, ⟨"6.19", 3⟩, ⟨"6.19", 6⟩, ⟨"6.32", 0⟩, ⟨"6.33", 0⟩, ⟨"9.04", 2⟩]

/-- Art. 1.26 lid 1: de bevoegde autoriteit kan voor een vergaand geautomatiseerd of op afstand bestuurd schip ontheffing verlenen, voor ten hoogste twee
jaar (hier in maanden). Lid 2 laat voorschriften en beperkingen toe. -/
@[artikel "1.26" 1]
def art1_26_magOntheffen (overgenomenTaken : List String) (opAfstandBestuurd : Bool) (b : Bepaling) (maanden : Nat) : Bool :=
  (art1_01_D16_vergaandGeautomatiseerd overgenomenTaken || opAfstandBestuurd) &&
    (art1_26_bepalingen.contains b || art1_26_bepalingen.contains { b with lid := 0 }) && decide (maanden ≤ 24)

/-- **Een zelfvarend schip houdt een schipper, maar die hoeft niet aan boord te zijn.** Van art. 1.02 lid 4 (aan boord tijdens de vaart) kan ontheffing
worden verleend, van lid 1 (een schipper) en van goed zeemanschap (art. 1.04 en 1.05) niet. -/
theorem art1_26_schipperAanDeWal (taken : List String) (m : Nat) :
    art1_26_magOntheffen taken true ⟨"1.02", 4⟩ 24 = true ∧ art1_26_magOntheffen taken true ⟨"1.02", 1⟩ m = false ∧
      art1_26_magOntheffen taken true ⟨"1.04", 0⟩ m = false ∧ art1_26_magOntheffen taken true ⟨"1.05", 0⟩ m = false := by
  simp [art1_26_magOntheffen, art1_26_bepalingen]

/-- **Ook een zelfvarend schip moet verkeersaanwijzingen opvolgen.** Van medewerking aan ambtenaren die aan boord willen (1.20) kan ontheffing worden verleend, van
art. 1.19 niet. -/
theorem art1_26_verkeersaanwijzing (taken : List String) (m : Nat) :
    art1_19_overtreding true false = true ∧ art1_26_magOntheffen taken true ⟨"1.19", 0⟩ m = false ∧
      art1_20_overtreding true false = true ∧ art1_26_magOntheffen taken true ⟨"1.20", 0⟩ 24 = true := by
  simp [art1_19_overtreding, art1_20_overtreding, art1_26_magOntheffen, art1_26_bepalingen]

/-- Een ontheffing voor precies twee jaar kan, voor een maand langer niet. -/
theorem art1_26_tweeJaar :
    art1_26_magOntheffen ["sturen"] false ⟨"6.32", 1⟩ 24 = true ∧ art1_26_magOntheffen ["sturen"] false ⟨"6.32", 1⟩ 25 = false := by decide

/-- Een gewoon schip krijgt deze ontheffing nooit. -/
theorem art1_26_gewoonSchip (b : Bepaling) (m : Nat) : art1_26_magOntheffen [] false b m = false := rfl

/-- **Bevinding: voor de nieuwe plichten bij een stilliggend schip zonder schipper wijst art. 1.02 lid 5 niemand aan.** Het LNG-kenteken (art. 2.06) en
de walstroom (art. 7.06a) staan niet in de lijst van de exploitant en niet in die van de wachtsman. De andere kentekens (art. 2.01 en 2.02) staan er
wel in. -/
theorem art1_02_lid5_nieuwePlichten :
    let s : Art1_02_Situatie := { heeftSchipper := false, stilliggend := true }
    art1_02_verantwoordelijk s ⟨"2.06", 0⟩ = [] ∧ art1_02_verantwoordelijk s ⟨"7.06a", 0⟩ = [] ∧
      art1_02_verantwoordelijk s ⟨"2.02", 0⟩ = [.exploitant] := by decide

end Wetgeving.Binnenvaartpolitiereglement
