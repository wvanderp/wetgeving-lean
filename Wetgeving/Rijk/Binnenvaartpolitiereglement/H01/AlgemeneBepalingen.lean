import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H01.Begrippen

/-!
# Binnenvaartpolitiereglement, art. 1.02–1.24: algemene bepalingen

Bron en keuzes: zie `Begrippen`. Art. 1.01a is vervallen; art. 1.16 en 1.22 zijn "niet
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

/-- Art. 1.02 lid 2, 5 en 6: wie verantwoordelijk is voor de naleving van een bepaling. Lid 2:
de schipper, tenzij de bepaling de naleving aan een ander opdraagt (die gevallen staan in de
artikelen zelf, zoals art. 1.03, 8.04 en 8.05). -/
@[artikel "1.02"]
def art1_02_verantwoordelijk (s : Art1_02_Situatie) (b : Bepaling) : List Verantwoordelijke :=
  if s.heeftSchipper then [.schipper]
  else if s.stilliggend then
    (if art1_02_lid5a.contains b then [.exploitant] else []) ++
    (if art1_02_lid5b.contains b then [.wachtsman, .toezichthouder] else []) ++
    (if s.zeeschipOnderBeslag && s.anderenKunnenNietVoorzien && art1_02_lid6.contains b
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

/-! ## Art. 1.07: belading -/

/-- Art. 1.07 lid 1 en 2: belading en vrij uitzicht. -/
@[artikel "1.07"]
structure Art1_07_Feiten where
  /-- Lid 1: het schip zinkt in tot over de onderkant van de inzinkingsmerken of de lijn voor de
  uitwatering voor deze vaarweg. -/
  teDiepIngezonken : Bool
  /-- Lid 2: de stabiliteit is door de wijze van belading in gevaar. -/
  stabiliteitInGevaar : Bool
  /-- Lid 2: de afstand voor het schip waarop het vrije uitzicht door de lading is beperkt. -/
  uitzichtBeperktTot : Meter
  /-- Lid 2 onder a–d: radar en camera's waarborgen het uitzicht van 350 tot 500 m, art. 6.32
  lid 1 is nageleefd, radarantennes en camera's zitten aan de boeg en zijn erkend volgens art.
  7.02 ROSR 1995. -/
  radarEnCameraVoorwaarden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1.07 lid 2: de toegestane beperking van het vrije uitzicht voor het schip. -/
@[artikel "1.07" 2]
def art1_07_lid2_maxBeperking (f : Art1_07_Feiten) : Meter :=
  if f.radarEnCameraVoorwaarden then 500 else 350

/-- Art. 1.07 lid 1 en 2: het schip mag (wat de belading betreft) deelnemen. -/
@[artikel "1.07"]
def art1_07_toegestaan (f : Art1_07_Feiten) : Bool :=
  !f.teDiepIngezonken && !f.stabiliteitInGevaar &&
    decide (f.uitzichtBeperktTot ≤ art1_07_lid2_maxBeperking f)

/-- Art. 1.07 lid 3: containerschepen waarvan de stabiliteit voor de reis moet worden
gecontroleerd. -/
@[artikel "1.07" 3]
def art1_07_lid3_stabiliteitscontrole (breedte : Cm) (lagen rijenNaastElkaar : Nat) : Bool :=
  if breedte < 950 then decide (1 < lagen)
  else if breedte < 1100 then decide (2 < lagen)
  else (decide (3 < rijenNaastElkaar) && decide (2 < lagen)) || decide (3 < lagen)

/-- Bevinding: lid 3 onder b zegt "9,50 m tot 11 m", onder c "11 m of meer". Een schip van
precies 9,50 m valt onder b; met deze lezing ("tot" exclusief) sluiten de drie onderdelen op
elkaar aan. -/
example : art1_07_lid3_stabiliteitscontrole 950 2 1 = false := rfl
example : art1_07_lid3_stabiliteitscontrole 949 2 1 = true := rfl

/-! ## Art. 1.08: reddingsvesten -/

/-- Art. 1.08 lid 1 onder a–d: wanneer de opvarenden van een schip voor bedrijfsmatig vervoer
(art. 1 lid 1 Binnenvaartwet) een reddingsvest moeten dragen. -/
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

/-- Art. 1.09 lid 3: bemanning van een snel schip in de stuurhut. -/
@[artikel "1.09" 3]
structure Art1_09_Lid3 where
  roerHeeftVaarbewijsEnRadarpatent : Bool
  /-- Tijdens het snel varen: een tweede persoon met vaarbevoegdheidsbewijs en radarpatent in
  de stuurhut. -/
  tweedePersoonInStuurhut : Bool
  snelVarend : Bool
  deriving DecidableEq, Repr

@[artikel "1.09" 3]
def art1_09_lid3_nageleefd (v : Vaartuig) (s : Art1_09_Lid3) : Bool :=
  !art1_01_A5_snelSchip v ||
    (s.roerHeeftVaarbewijsEnRadarpatent && (!s.snelVarend || s.tweedePersoonInStuurhut))

/-- Art. 1.09 lid 4: degene die stuurt kan inlichtingen en aanwijzingen vernemen en geven, heeft
voldoende vrij uitzicht (of een optisch hulpmiddel of uitkijk ter compensatie) en kan
geluidsseinen horen; bij bijzondere omstandigheden is er een uitkijk of luisterpost. Bij varen op
radar geldt de eis van uitzicht niet (art. 6.32 lid 2). -/
@[artikel "1.09" 4]
def art1_09_lid4_nageleefd (communicatie vrijUitzicht compensatie geluidHoorbaar
    bijzondereOmstandigheden uitkijkAanwezig opRadar : Bool) : Bool :=
  communicatie && (opRadar || vrijUitzicht || compensatie) && geluidHoorbaar &&
    (!bijzondereOmstandigheden || uitkijkAanwezig)

/-! ## Art. 1.10 en 1.11: bescheiden en reglement aan boord -/

/-- Art. 1.10 lid 1 onder a–j: de scheepsbescheiden. -/
@[artikel "1.10" 1]
inductive Bescheid where
  | meetbrief
  | adnBescheiden
  | vaarbevoegdheidsbewijs
  | radarpatent
  | handboekMarifonie
  | registratiebewijsFrequentieruimte
  | marifoonBedieningscertificaat
  | certificaatVanOnderzoek
  | certificaatNavigatielantaarns
  | registratiebewijsSnelleMotorboot
  deriving DecidableEq, Repr

/-- Art. 1.10 lid 1 en 2: welke van de wettelijk vereiste bescheiden aan boord moeten zijn. Lid
2: een duwbak met een gestempelde metalen plaat (lid 2 en 3) hoeft de meetbrief en het
certificaat van onderzoek niet aan boord te hebben; die liggen bij de eigenaar. Lid 1 onder d:
het radarpatent hoeft niet aan boord als het Rijnpatent de vermelding "Radar" heeft. -/
@[artikel "1.10"]
def art1_10_aanBoordVereist (b : Bescheid) (wettelijkVereist duwbakMetPlaat rijnpatentRadar :
    Bool) : Bool :=
  wettelijkVereist &&
    match b with
    | .meetbrief | .certificaatVanOnderzoek => !duwbakMetPlaat
    | .radarpatent => !rijnpatentRadar
    | _ => true

/-- Art. 1.10 lid 3: de metalen plaat op een duwbak. -/
@[artikel "1.10" 3]
structure Art1_10_Plaat where
  letterhoogte : Nat  -- mm
  hoogte : Nat        -- mm
  lengte : Nat        -- mm
  ingehaktOfIngeslagen : Bool
  achterschipStuurboordZichtbaar : Bool
  gestempeldDoorCommissie : Bool
  deriving DecidableEq, Repr

@[artikel "1.10" 3]
def art1_10_lid3_plaatVoldoet (p : Art1_10_Plaat) : Bool :=
  decide (6 ≤ p.letterhoogte) && decide (60 ≤ p.hoogte) && decide (120 ≤ p.lengte) &&
    p.ingehaktOfIngeslagen && p.achterschipStuurboordZichtbaar && p.gestempeldDoorCommissie

/-- Art. 1.10 lid 4: de bescheiden worden op eerste vordering aan de bevoegde autoriteit
overgelegd. Lid 5: het handboek mag elektronisch. -/
@[artikel "1.10" 4]
def art1_10_lid4_nageleefd (gevorderd overgelegd : Bool) : Bool := !gevorderd || overgelegd

/-- Art. 1.11: een bijgewerkt (eventueel elektronisch) exemplaar van het BPR aan boord. Lid 2:
niet voor een groot schip zonder bemanningsverblijf of een klein open schip. -/
@[artikel "1.11"]
def art1_11_reglementVereist (v : Vaartuig) (bemanningsverblijf : Bool) : Bool :=
  !(art1_01_A3_grootSchip v && !bemanningsverblijf) && !(art1_01_A4_kleinSchip v && v.open_)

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

/-- Bevinding: art. 1.24 spreekt van "de voorschriften van dit besluit" waar het reglement is
bedoeld (het Vaststellingsbesluit is het besluit). -/
theorem art1_24_zeemanschapBlijft (h : Hulpdienst) :
    art1_24_afwijkingToegestaan h ⟨"1.04", 0⟩ true = false := rfl

end Wetgeving.Binnenvaartpolitiereglement
