import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H03.Tekens
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H01.AlgemeneBepalingen

/-!
# Binnenvaartpolitiereglement, hoofdstuk 3 afdeling III en IV: stilliggen en bijzondere tekens

Bron en keuzes: zie `Tekens`.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-! ## Art. 3.20: stilliggende schepen -/

/-- Art. 3.20 lid 5 onder a–e: wanneer een stilliggend schip geen tekens hoeft te voeren. -/
@[artikel "3.20" 5]
structure Art3_20_Lid5 where
  /-- a: vaarweg of gedeelte aangewezen door de bevoegde autoriteit. -/
  aangewezenVaarweg : Bool := false
  /-- b: varen is er niet mogelijk of verboden. -/
  varenOnmogelijkOfVerboden : Bool := false
  /-- c: gemeerd aan de oever en door verlichting daar voldoende zichtbaar. -/
  gemeerdEnVerlicht : Bool := false
  /-- d: op een veilige ligplaats. -/
  veiligeLigplaats : Bool := false
  /-- e: op een door de bevoegde autoriteit aangeduide ligplaats met toestemming de tekens weg te
  laten. -/
  toestemmingAangeduideLigplaats : Bool := false
  deriving DecidableEq, Repr

@[artikel "3.20" 5]
def art3_20_lid5_vrijgesteld (u : Art3_20_Lid5) : Bool :=
  u.aangewezenVaarweg || u.varenOnmogelijkOfVerboden || u.gemeerdEnVerlicht ||
    u.veiligeLigplaats || u.toestemmingAangeduideLigplaats

/-- Het soort stilliggend schip van art. 3.20. -/
@[artikel "3.20"]
inductive Art3_20_Soort where
  /-- Lid 1: groot schip, direct of indirect aan de oever gemeerd. -/
  | grootAanOever (tweeLichten : Bool)
  /-- Lid 2: groot schip, niet aan de oever gemeerd (bijvoorbeeld ten anker in de rivier). -/
  | grootVrij
  /-- Lid 3: duwstel niet aan de oever; `schepen` het aantal schepen, `duwbakken` het aantal
  bakken (ten hoogste vier lichten op de bakken als de contour goed blijkt). `voorsteBuitenste`: hoeveel
  schepen vooraan aan de buitenzijden liggen; elk daarvan voert overdag een bol, net als de duwboot. -/
  | duwstelVrij (duwbakken voorsteBuitenste : Nat)
  /-- Lid 4: klein schip (niet de bijboot). -/
  | klein (aanOever : Bool)
  deriving DecidableEq, Repr

/-- Art. 3.20 lid 1–4: de tekens van een stilliggend schip. Lid 5: niet in de daar genoemde
gevallen. Lid 6: niet voor veerponten op hun aanlegplaats (art. 3.22) en schepen van art. 3.25. -/
@[artikel "3.20"]
def art3_20 (s : Art3_20_Soort) (u : Art3_20_Lid5) (art3_22_of_3_25 : Bool) : Tekens :=
  if art3_20_lid5_vrijgesteld u || art3_22_of_3_25 then {} else
  match s with
  | .grootAanOever twee => { nacht := List.replicate (if twee then 2 else 1) (rondom .wit .gewoon) }
  | .grootVrij => { nacht := [rondom .wit .gewoon, rondom .wit .gewoon], dag := [⟨.bol, .zwart⟩] }
  | .duwstelVrij bakken voorste =>
      { nacht := List.replicate (1 + min bakken 4) (rondom .wit .gewoon), dag := List.replicate (1 + voorste) ⟨.bol, .zwart⟩ }
  | .klein aanOever =>
      { nacht := [rondom .wit .gewoon], dag := if aanOever then [] else [⟨.bol, .zwart⟩] }

/-- Art. 3.20 lid 2: hoogte in cm van de twee lichten van een groot schip dat vrij stilligt:
voorop ten minste 4 m, achter ten minste 2 m en ten minste 2 m lager dan voorop. -/
@[artikel "3.20" 2]
def art3_20_lid2_hoogtenInOrde (voor achter : Cm) : Bool :=
  decide (400 ≤ voor) && decide (200 ≤ achter) && decide (achter + 200 ≤ voor)

/-- Een groot schip dat vrij stilligt, voert overdag een zwarte bol, een schip aan de oever niet.
-/
theorem art3_20_bol :
    (art3_20 .grootVrij {} false).dag = [⟨.bol, .zwart⟩] ∧
      (art3_20 (.grootAanOever false) {} false).dag = [] := ⟨rfl, rfl⟩

/-- **Een vrij stilliggend duwstel toont ook overdag hoe lang het is.** Anders dan een groot schip voert het behalve op de duwboot ook vooraan
een bol, en twee als er vooraan meer dan één bak breed ligt (lid 3). -/
theorem art3_20_lid3_bollen (bakken voorste : Nat) (h : 0 < voorste) :
    (art3_20 .grootVrij {} false).dag.length < (art3_20 (.duwstelVrij bakken voorste) {} false).dag.length := by
  simp [art3_20, art3_20_lid5_vrijgesteld]; omega

/-! ## Art. 3.21–3.24 -/

/-- Art. 3.21: art. 3.14 geldt ook bij stilliggen. -/
@[artikel "3.21"]
def art3_21 (stoffen : List GevaarlijkeStof) : Tekens := art3_14 stoffen

/-- Art. 3.22 lid 1: een niet-vrijvarende veerpont op zijn aanlegplaats voert de lichten van art.
3.16 lid 1 (en de ankerschuit die van lid 2). Lid 2: een vrijvarende veerpont in dienst ook, en
hij mag boordlichten en heklicht blijven voeren; buiten dienst dooft hij die en het groene licht.
-/
@[artikel "3.22" 1]
def art3_22 (vrijvarend inDienst blijftBoordEnHek : Bool) : Tekens :=
  if vrijvarend && !inDienst then { nacht := [rondom .wit .helder] }
  else art3_16 false ++
    (if vrijvarend && blijftBoordEnHek then { nacht := boordlichten ++ [heklicht] } else {})

/-- Art. 3.23: een stilliggend drijvend voorwerp of drijvende inrichting voert witte gewone
rondom lichten om de omtrek aan de zijde van het vaarwater aan te duiden. Art. 3.20 lid 5 is van
overeenkomstige toepassing. -/
@[artikel "3.23"]
def art3_23 (n : Nat) (u : Art3_20_Lid5) : Tekens :=
  if art3_20_lid5_vrijgesteld u then {} else { nacht := List.replicate n (rondom .wit .gewoon) }

/-- Art. 3.24: een stilliggend schip met een net of uitlegger in of bij het vaarwater op een
vaarweg met stroom: wit gewoon rondom licht of gele vlag bij het net. -/
@[artikel "3.24"]
def art3_24 (stroom netBijVaarwater : Bool) : Tekens :=
  if stroom && netBijVaarwater then { nacht := [rondom .wit .gewoon], dag := [⟨.vlag, .geel⟩] }
  else {}

/-! ## Art. 3.25: drijvende werktuigen, werkende, vastgevaren en gezonken schepen -/

/-- De zijde van een schip ten opzichte van de doorvaart. -/
structure Zijdetekens where
  /-- Tekens aan de zijde waar de doorvaart vrij is. -/
  vrij : Tekens
  /-- Tekens aan de zijde waar de doorvaart niet vrij is. -/
  nietVrij : Tekens
  deriving DecidableEq, Repr

/-- Art. 3.25 lid 1 onder a en b: zonder bescherming tegen waterbeweging. Vrije zijde: twee
groene lichten of ruiten; andere zijde: een rood licht of rode bol. -/
@[artikel "3.25" 1]
def art3_25_lid1_ab (s : Sterkte) : Zijdetekens :=
  { vrij := { nacht := [rondom .groen s, rondom .groen s], dag := [⟨.ruit, .groen⟩, ⟨.ruit, .groen⟩] },
    nietVrij := { nacht := [rondom .rood s], dag := [⟨.bol, .rood⟩] } }

/-- Art. 3.25 lid 1 onder c en d: met bescherming tegen hinderlijke waterbeweging. Vrije zijde:
rood boven wit, of een rood-wit bord; andere zijde: een rood licht of rood bord. -/
@[artikel "3.25" 1]
def art3_25_lid1_cd (s : Sterkte) : Zijdetekens :=
  { vrij := { nacht := [rondom .rood s, rondom .wit s], dag := [⟨.bordRoodWit, .rood⟩] },
    nietVrij := { nacht := [rondom .rood s], dag := [⟨.bord, .rood⟩] } }

/-- Art. 3.25: wie de tekens voert. -/
@[artikel "3.25"]
inductive Art3_25_Geval where
  /-- Lid 1: een drijvend werktuig in bedrijf, of een schip dat in het vaarwater werkt, peilt of
  meet. -/
  | werkend (beschermingGewenst : Bool)
  /-- Lid 2: vastgevaren of gezonken: altijd de tekens onder c en d. -/
  | vastgevarenOfGezonken
  deriving DecidableEq, Repr

/-- Art. 3.25 lid 1 en 2. Lid 3: de bevoegde autoriteit kan ontheffing verlenen van lid 1 (niet
van lid 2). -/
@[artikel "3.25"]
def art3_25 (g : Art3_25_Geval) (s : Sterkte) (ontheffing : Bool) : Option Zijdetekens :=
  match g with
  | .werkend b => if ontheffing then none else some (if b then art3_25_lid1_cd s else art3_25_lid1_ab s)
  | .vastgevarenOfGezonken => some (art3_25_lid1_cd s)

/-- De vrije zijde van een vastgevaren schip toont rood boven wit; aan de andere zijde rood. Wie
langs de rode kant vaart, overtreedt art. 6.22 lid 3. -/
theorem art3_25_vastgevaren (s : Sterkte) (o : Bool) :
    art3_25 .vastgevarenOfGezonken s o = some (art3_25_lid1_cd s) := rfl

/-! ## Art. 3.26: ankers die gevaar kunnen vormen -/

/-- Art. 3.26 lid 1: een schip met een gevaarlijk uitgezet anker voert 's nachts een tweede wit
gewoon rondom licht, ongeveer 1 m onder het licht van art. 3.20. Lid 3: elk anker wordt
aangeduid door een gele boei met radarreflector. -/
@[artikel "3.26" 1]
def art3_26_lid1_3 (ankers : Nat) : Tekens :=
  { nacht := [rondom .wit .gewoon],
    dag := List.replicate ankers ⟨.boeiMetRadarreflector, .geel⟩ }

/-- Art. 3.26 lid 4: bij een drijvend werktuig wordt het anker 's nachts aangeduid met een boei
met wit gewoon rondom licht en radarreflector, overdag met een gele boei met radarreflector. -/
@[artikel "3.26" 4]
def art3_26_lid4 (ankers : Nat) : Tekens :=
  { nacht := List.replicate ankers (rondom .wit .gewoon),
    dag := List.replicate ankers ⟨.boeiMetRadarreflector, .geel⟩ }

/-- Bevinding: lid 3 verlangt de gele boei bij elk schip, voorwerp of inrichting zonder te zeggen
of dat ook 's nachts geldt of verlicht moet zijn; alleen bij een drijvend werktuig (lid 4) moet de
boei 's nachts een licht hebben. Een gevaarlijk anker van een gewoon schip is 's nachts dus
alleen aan het extra licht aan boord te herkennen. -/
theorem art3_26_ankerboeiOnverlicht : (art3_26_lid1_3 1).nacht.length = 1 := rfl

/-! ## Art. 3.27–3.30: blauw, geel, bescherming en nood -/

/-- Art. 3.27: een schip van ambtenaren belast met toezicht of opsporing mag een blauw gewoon
rondom flikkerlicht of licht dat snel flikkert tonen; een brandweerboot op weg naar of bij hulp ook, en een
reddingsvaartuig bij een reddingsoperatie met toestemming van de bevoegde autoriteit. -/
@[artikel "3.27"]
def art3_27_mag (wie : Option Hulpdienst) (opWegOfBiedtHulp toestemming : Bool) : Bool :=
  match wie with
  | some .handhaving => true
  | some .brandweer => opWegOfBiedtHulp
  | some .redding => toestemming
  | none => false

@[artikel "3.27"]
def art3_27_teken (snel : Bool) : Licht :=
  rondom .blauw .gewoon (if snel then .snelFlikker else .flikker)

/-- Art. 3.28: werkzaamheden in of nabij het vaarwater: met toestemming een geel helder of gewoon
rondom flikkerlicht of licht dat snel flikkert. -/
@[artikel "3.28"]
def art3_28_mag (werkzaamheden toestemming : Bool) : Bool := werkzaamheden && toestemming

/-- Art. 3.29 lid 2: wie zich tegen hinderlijke waterbeweging mag beschermen met de tekens van lid
1 (rood boven wit, of een rood-wit bord). -/
@[artikel "3.29" 2]
def art3_29_lid2_mag (zwaarBeschadigdOfWerkend nietManoeuvreerbaarSchip schriftelijkeToestemming :
    Bool) : Bool :=
  zwaarBeschadigdOfWerkend || nietManoeuvreerbaarSchip || schriftelijkeToestemming

@[artikel "3.29" 1]
def art3_29_lid1 (s : Sterkte) : Tekens :=
  { nacht := [rondom .rood s, rondom .wit s], dag := [⟨.bordRoodWit, .rood⟩] }

/-- Art. 3.30 lid 1: de noodtekens. -/
@[artikel "3.30" 1]
inductive Noodteken where
  | gezwaaidLichtOfVlag
  | vuurpijlenLichtkogelsRookbommenOfVlammen
  /-- Overdag een vlag met daarboven of daaronder een bol. -/
  | vlagMetBol
  deriving DecidableEq, Repr

/-- Art. 3.30 lid 1: een in nood verkerend schip dat hulp wil inroepen mag deze tekens tonen. -/
@[artikel "3.30" 1]
def art3_30_lid1_mag (inNood hulpInroepen : Bool) (_ : Noodteken) : Bool := inNood && hulpInroepen

/-- Art. 3.30 lid 3: verzoek om medische hulp: vier korte stoten en één lange stoot.
Bevinding: dit is een geluidssein in een hoofdstuk over optische tekens. Bijlage 6 onder A
verwijst ervoor naar "3.46, lid 3", een artikel dat niet bestaat. -/
@[artikel "3.30" 3]
def art3_30_lid3_medischeHulp : List Stoot := [.kort, .kort, .kort, .kort, .lang]

/-! ## Art. 3.31–3.33: verbodsborden aan boord -/

/-- Art. 3.31–3.33: het bord dat het verbod aanduidt, als een wettelijke bepaling het verbod
oplegt. Art. 3.31 lid 2, 3.32 lid 2 en 3.33 lid 2: 's nachts verlicht. -/
@[artikel "3.31"]
inductive Verbodsbord where
  /-- Art. 3.31: verbod van toegang voor onbevoegden. -/
  | toegang
  /-- Art. 3.32: verbod te roken of onbeschermd licht of vuur te gebruiken. -/
  | roken
  /-- Art. 3.33: verbod evenwijdig dicht bij het schip ligplaats te nemen; de driehoek geeft de
  afstand in meters. -/
  | ligplaats (afstand : Meter)
  deriving DecidableEq, Repr

def Verbodsbord.vorm : Verbodsbord → Vorm
  | .toegang => .bordVerbodToegang
  | .roken => .bordVerbodRoken
  | .ligplaats _ => .bordVerbodLigplaats

/-- Wat er op het symbool of bord staat. -/
@[artikel "3.31" 1, artikel "3.32" 1]
inductive Afbeelding where
  /-- Art. 3.31, sinds 2025: een afwerende hand (eerst een voetganger). -/
  | afwerendeHand
  /-- Art. 3.32, sinds 2025: een brandende lucifer (eerst een rokende sigaret). -/
  | brandendeLucifer
  /-- Art. 3.33: een driehoek met de afstand in meters. -/
  | driehoekMetAfstand
  deriving DecidableEq, Repr

@[artikel "3.31" 1, artikel "3.32" 1]
def Verbodsbord.afbeelding : Verbodsbord → Afbeelding
  | .toegang => .afwerendeHand
  | .roken => .brandendeLucifer
  | .ligplaats _ => .driehoekMetAfstand

/-- De twee ronde symbolen hebben dezelfde maat. Alleen de afbeelding vertelt een bezoeker of hij niet aan boord mag of niet mag roken. -/
theorem art3_31_32_verschil (m : Maten) (klein : Bool) :
    art3_03_04_maten Verbodsbord.toegang.vorm m klein = art3_03_04_maten Verbodsbord.roken.vorm m klein ∧
      Verbodsbord.toegang.afbeelding ≠ Verbodsbord.roken.afbeelding := ⟨rfl, by decide⟩

/-- Art. 3.33 lid 3: het bord van art. 3.33 wordt niet gevoerd door een schip of samenstel van
art. 3.21 (dat gevaarlijke stoffen vervoert en blauwe tekens voert); voor hen gelden de afstanden
van art. 7.07. -/
@[artikel "3.33" 3]
def art3_33_lid3_vanToepassing (blauweTekens : Bool) : Bool := !blauweTekens

/-! ## Art. 3.34–3.38 -/

/-- Art. 3.34 lid 1: een varend schip dat door werkzaamheden beperkt manoeuvreerbaar is: naast
de tekens van art. 3.08 's nachts rood-wit-rood boven elkaar, overdag bol-ruit-bol (zwart). -/
@[artikel "3.34" 1]
def art3_34_lid1 (s : Sterkte) : Tekens :=
  { nacht := [rondom .rood s, rondom .wit s, rondom .rood s],
    dag := [⟨.bol, .zwart⟩, ⟨.ruit, .zwart⟩, ⟨.bol, .zwart⟩] }

/-- Art. 3.34 lid 2 en 3: aanvullend per zijde. Niet-vrije zijde: twee rode lichten of zwarte
bollen; vrije zijde: twee groene lichten of zwarte ruiten. Bij vrije doorvaart aan beide zijden:
aan beide zijden de tekens van de vrije zijde. -/
@[artikel "3.34" 2]
def art3_34_lid2_3 (s : Sterkte) : Zijdetekens :=
  { vrij := { nacht := [rondom .groen s, rondom .groen s], dag := [⟨.ruit, .zwart⟩, ⟨.ruit, .zwart⟩] },
    nietVrij := { nacht := [rondom .rood s, rondom .rood s], dag := [⟨.bol, .zwart⟩, ⟨.bol, .zwart⟩] } }

/-- Art. 3.34 lid 4: de zijdetekens hangen niet hoger dan het laagste teken van lid 1 en ten minste 2 m daarvan verwijderd, in welke
richting ook (`laagsteLid1` en `zijdeteken`: hoogte in cm; `afstand` ertussen in cm). -/
@[artikel "3.34" 4]
def art3_34_lid4_inOrde (laagsteLid1 zijdeteken afstand : Cm) : Bool := decide (zijdeteken ≤ laagsteLid1) && decide (200 ≤ afstand)

/-- **De zijdetekens mogen even hoog hangen als het laagste teken van lid 1**, als zij er 2 m naast hangen. Recht eronder moeten zij dus 2 m lager. -/
theorem art3_34_lid4_ernaast (h z : Cm) :
    art3_34_lid4_inOrde h h 200 = true ∧ art3_34_lid4_inOrde h (h + 1) 200 = false ∧
      (z ≤ h → (art3_34_lid4_inOrde h z (h - z) = true ↔ z + 200 ≤ h)) := by
  refine ⟨by simp [art3_34_lid4_inOrde], ?_, fun hz => ?_⟩
  · have : ¬ h + 1 ≤ h := Nat.not_succ_le_self h
    simp [art3_34_lid4_inOrde, this]
  · simp only [art3_34_lid4_inOrde, Bool.and_eq_true, decide_eq_true_eq]; unfold Cm at *; omega

/-- Art. 3.34 lid 5: in plaats daarvan mogen de tekens van art. 3.25 worden gevoerd. Bevinding:
art. 3.25 geeft aan de niet-vrije zijde één rood licht, art. 3.34 twee. Art. 6.22 lid 3 noemt
beide tekenvormen, zodat het verbod langs de niet-vrije zijde te varen in beide gevallen geldt.
-/
theorem art3_34_lid5_verschil (s : Sterkte) :
    (art3_25_lid1_ab s).nietVrij.nacht.length = 1 ∧ (art3_34_lid2_3 s).nietVrij.nacht.length = 2 :=
  ⟨rfl, rfl⟩

/-- Art. 3.35: mijnenopruiming: drie groene rondom lichten (mast en ra) of drie zwarte bollen,
naast de tekens van art. 3.08. Afstand: art. 6.18 lid 3. -/
@[artikel "3.35"]
def art3_35 (s : Sterkte) : Tekens :=
  { nacht := List.replicate 3 (rondom .groen s), dag := List.replicate 3 ⟨.bol, .zwart⟩ }

/-- Art. 3.36: loodsboot: wit boven rood in de mast, boordlichten en heklicht; overdag een blauwe
vlag met de witte letter L. -/
@[artikel "3.36"]
def art3_36 (s : Sterkte) : Tekens :=
  { nacht := [rondom .wit s, rondom .rood s] ++ boordlichten ++ [heklicht],
    dag := [⟨.vlagLetterL, .blauw⟩] }

/-- Art. 3.37: vissersschip: groen boven wit (het onderste ten minste 2 m boven de
boordlichten), boordlichten en heklicht, eventueel een toplicht achter en boven het groen;
overdag een diabolo. -/
@[artikel "3.37"]
def art3_37 (s : Sterkte) (metToplicht : Bool) : Tekens :=
  { nacht := [rondom .groen s, rondom .wit s] ++ boordlichten ++ [heklicht] ++
      (if metToplicht then [toplicht] else []),
    dag := [⟨.diabolo, .zwart⟩] }

/-- Art. 3.38: bij duiken voert het schip de internationale seinvlag A (of een stijve replica),
's nachts verlicht. Lid 2: mag ook bij duiken vanaf de wal. -/
@[artikel "3.38"]
def art3_38 : Tekens := { dag := [⟨.seinvlagA, .wit⟩] }

/-- Loodsboot en vissersschip zijn 's nachts aan hun bovenste mastlicht te onderscheiden: wit
boven rood tegen groen boven wit. -/
theorem art3_36_37_verschil (s : Sterkte) :
    (art3_36 s).nacht.head? = some (rondom .wit s) ∧
      (art3_37 s false).nacht.head? = some (rondom .groen s) := ⟨rfl, rfl⟩

end Wetgeving.Binnenvaartpolitiereglement
