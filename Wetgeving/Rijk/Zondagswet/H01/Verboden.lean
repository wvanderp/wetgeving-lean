import Basis.Verwijzing
import Basis.Tijd
import Wetgeving.Rijk.BesluitArt4Lid4Zondagswet.H01.Uitzondering
import Wetgeving.Rijk.Gemeentewet.H11.Burgemeester
import Wetgeving.Rijk.WetOpenbareManifestaties.H01.Begrippen
import Wetgeving.Rijk.Grondwet.H01.Grondrechten
import Wetgeving.Rijk.Winkeltijdenwet.H01.Verboden

/-!
# Zondagswet, art. 1–6 en 7 lid 4: gelijkgestelde dagen en de verboden

Bron: BWBR0002120, toestand 1 april 1994 (`BWBR0002120_1994-04-01_0.xml` uit de
BWB-repository; de laatste toestand, ook geldend op 9 februari 2024).
<https://wetten.overheid.nl/BWBR0002120/2024-02-09>

De wet heeft geen hoofdstukken; de artikelen zijn doorlopend genummerd. Alles staat in `H01`:
de verboden hier, art. 7 lid 1–3, 8, 10, 12 en 13 in `Slotbepalingen`.

Keuzes:
* Een tijdstip is de kloktijd in minuten sinds middernacht, met de kenmerken van die
  kalenderdag (zondag, welke feestdagen van art. 1, en of de raad de dag op grond van art. 7
  lid 4 heeft aangewezen). De kalender zelf is invoer.
* "voor 13 uur" en "na 13 uur" volgen de halfopen lezing van de APV (`Wetgeving.APVNissewaard2020.tussen`): om precies
  13.00 uur geldt het ochtendverbod niet meer en is ontheffing "voor de tijd na 13 uur" mogelijk.
* Open normen ("strikte noodzaak", "genoegzame reden", "gehinderd", "verstoren",
  "openbare vermakelijkheid") zijn invoer (README, conventie 3).
* Of een geluid "op een afstand van meer dan 200 meter … hoorbaar is" wordt ingevoerd als de
  grootste afstand in meters waarop het hoorbaar is.
-/

namespace Wetgeving.Zondagswet

/-! ## Art. 1: met de zondag gelijkgestelde dagen -/

/-- De feestdagen die art. 1 met de zondag gelijkstelt. -/
inductive Feestdag where
  | hemelvaartsdag
  | eersteKerstdag
  | tweedePaasdag
  | tweedePinksterdag
  | tweedeKerstdag
  | goedeVrijdag
  | nieuwjaarsdag
  deriving DecidableEq, Repr

/-- Art. 1 lid 1: Hemelvaartsdag en eerste Kerstdag gelden voor de hele wet als zondag. De
overige dagen (lid 2) alleen voor art. 2. -/
@[artikel "1" 1]
def Feestdag.voorDeHeleWet : Feestdag → Bool
  | .hemelvaartsdag | .eersteKerstdag => true
  | _ => false

/-- Een tijdstip met de kenmerken van de dag die de wet gebruikt. -/
structure Tijdstip where
  /-- De kalenderdag is een zondag. -/
  zondag : Bool
  feestdagen : List Feestdag := []
  /-- Art. 7 lid 4: de dag is een kerkelijke rust- of feestdag die de raad bij verordening heeft
  genoemd. -/
  aangewezenArt7Lid4 : Bool := false
  /-- Minuten sinds middernacht. -/
  minuut : Nat
  deriving DecidableEq, Repr

/-- Art. 1 lid 1: de dag geldt als "Zondag" voor de toepassing van de wet (art. 3–6). -/
@[artikel "1" 1]
def art1_lid1_zondag (t : Tijdstip) : Bool :=
  t.zondag || t.feestdagen.any Feestdag.voorDeHeleWet

/-- Art. 1 lid 2 met art. 7 lid 4: de dag geldt als "Zondag" voor de toepassing van art. 2.
Lid 2 voegt de tweede Paas-, Pinkster- en Kerstdag, Goede Vrijdag en Nieuwjaarsdag toe; art. 7
lid 4 de dagen die de raad bij verordening noemt. -/
@[artikel "1" 2]
def art1_lid2_zondagVoorArt2 (t : Tijdstip) : Bool :=
  art1_lid1_zondag t || !t.feestdagen.isEmpty || t.aangewezenArt7Lid4

/-- Wat voor de hele wet zondag is, is dat ook voor art. 2. -/
theorem art1_lid1_ookVoorArt2 (t : Tijdstip) (h : art1_lid1_zondag t = true) :
    art1_lid2_zondagVoorArt2 t = true := by
  simp [art1_lid2_zondagVoorArt2, h]

/-- Op Goede Vrijdag (geen zondag) geldt art. 2, maar niet art. 3–6. -/
theorem art1_goedeVrijdag :
    let t : Tijdstip := { zondag := false, feestdagen := [.goedeVrijdag], minuut := 10 * 60 }
    art1_lid2_zondagVoorArt2 t = true ∧ art1_lid1_zondag t = false := by decide

/-- Een tijdstip voor 13 uur. -/
def voor13 (t : Tijdstip) : Bool := decide (t.minuut < 13 * 60)

/-! ## Art. 2: gerucht bij kerken -/

/-- Feiten bij art. 2 lid 1. -/
@[artikel "2"]
structure Art2_Feiten where
  tijdstip : Tijdstip
  /-- In de nabijheid van kerken of andere gebouwen in gebruik voor de openbare eredienst. -/
  nabijKerk : Bool
  geruchtVerwekt : Bool
  /-- Open norm. -/
  striktNoodzakelijk : Bool := false
  /-- Open norm: de godsdienstoefening wordt erdoor gehinderd. -/
  godsdienstoefeningGehinderd : Bool
  deriving DecidableEq, Repr

/-- Art. 2 lid 1: verboden gerucht bij een kerk op zondag (in de ruime zin van art. 1 lid 2). -/
@[artikel "2" 1]
def art2_lid1_verboden (f : Art2_Feiten) : Bool :=
  art1_lid2_zondagVoorArt2 f.tijdstip && f.nabijKerk && f.geruchtVerwekt &&
    !f.striktNoodzakelijk && f.godsdienstoefeningGehinderd

/-- Art. 2 lid 2: de burgemeester treft de maatregelen tegen verkeersgerucht bij kerken. -/
@[artikel "2" 2]
def art2_lid2_bevoegd : Gemeentewet.Orgaan := .burgemeester

/-- Art. 2 lid 2: grond voor een maatregel (verbiedend of bevelend): op zondag veroorzaakt het
verkeer op land- en waterwegen bij een kerk meer hinderlijk gerucht dan met het oog op de eisen
van dat verkeer redelijkerwijze onvermijdelijk is. Het laatste is een open norm. -/
@[artikel "2" 2]
def art2_lid2_grondVoorMaatregel (t : Tijdstip) (verkeerNabijKerk meerDanOnvermijdelijk : Bool) :
    Bool :=
  art1_lid2_zondagVoorArt2 t && verkeerNabijKerk && meerDanOnvermijdelijk

/-! ## Art. 5a: provinciale aanwijzingen

Art. 5a staat hier vóór art. 3–5 omdat die artikelen het gebruiken. -/

/-- Art. 5a lid 1 en 2: Gedeputeerde Staten wijzen aan, na burgemeester en wethouders te horen. -/
@[artikel "5a" 1]
inductive Orgaan where
  | gemeente (o : Gemeentewet.Orgaan)
  | gedeputeerdeStaten
  /-- Art. 4 lid 4: bij algemene maatregel van bestuur. -/
  | kroon
  deriving DecidableEq, Repr

@[artikel "5a"]
def art5a_aanwijzingsorgaan : Orgaan := .gedeputeerdeStaten

/-- Art. 5a lid 1: aanwijzing "kan slechts geschieden binnen 18 maanden na het in werking treden
van dit artikel". -/
@[artikel "5a" 1]
def art5a_lid1_termijnMaanden : Nat := 18

/-- Art. 5a is ingevoegd bij de Wet openbare manifestaties (Stb. 1988, 157) en in werking
getreden op 27 april 1988. Maanden van april 1988 tot februari 2024. -/
@[artikel "5a"]
def art5a_maandenTotPeildatum : Nat := (2024 - 1988) * 12 + 2 - 4

/-- Art. 5a lid 1: een aanwijzing van GS is tijdig, `maanden` na inwerkingtreding van art. 5a
(afgerond naar boven), en na het horen van B en W. -/
@[artikel "5a" 1]
def art5a_lid1_aanwijzingGeldig (maanden : Nat) (bwGehoord : Bool) : Bool :=
  decide (maanden ≤ art5a_lid1_termijnMaanden) && bwGehoord

/-- Op de peildatum kan GS geen nieuwe tradities meer aanwijzen: de termijn liep in 1989 af. -/
theorem art5a_lid1_verlopen (b : Bool) :
    art5a_lid1_aanwijzingGeldig art5a_maandenTotPeildatum b = false := by
  simp [art5a_lid1_aanwijzingGeldig, art5a_maandenTotPeildatum, art5a_lid1_termijnMaanden]

/-- De provinciale aanwijzingen die voor een situatie gelden. -/
@[artikel "5a"]
structure Art5a_Aanwijzingen where
  /-- Lid 1: een (tijdig) door GS aangewezen traditie of gebruik, in 1953 in de gemeente
  bestaand en in het volksleven geworteld. -/
  traditie : Bool := false
  /-- Lid 2: de gemeente is door GS aangewezen; daar is geen ontheffing van art. 3 lid 1 of
  art. 4 mogelijk. -/
  geenOntheffingen : Bool := false
  deriving DecidableEq, Repr

/-! ## Art. 3: gerucht hoorbaar op meer dan 200 meter -/

/-- Feiten bij art. 3. -/
@[artikel "3"]
structure Art3_Feiten where
  tijdstip : Tijdstip
  /-- De grootste afstand (in meters) van het punt van verwekking waarop het gerucht hoorbaar is. -/
  hoorbaarTotMeter : Nat
  /-- Open norm. -/
  striktNoodzakelijk : Bool := false
  /-- Lid 2: het gerucht is een uiting tijdens een geoorloofde samenkomst, vergadering of
  betoging als bedoeld in de Wom. -/
  uitingBij : Option WetOpenbareManifestaties.Manifestatie := none
  /-- Lid 3: de burgemeester heeft ontheffing verleend. -/
  ontheffing : Bool := false
  provincie : Art5a_Aanwijzingen := {}
  deriving DecidableEq, Repr

/-- Art. 3 lid 1: het verbod, zonder de uitzonderingen. -/
@[artikel "3" 1]
def art3_lid1_verboden (f : Art3_Feiten) : Bool :=
  art1_lid1_zondag f.tijdstip && !f.striktNoodzakelijk && decide (200 < f.hoorbaarTotMeter)

/-- Art. 3 lid 2, eerste zin: uitingen bij Wom-manifestaties vallen buiten lid 1. -/
@[artikel "3" 2]
def art3_lid2_uitgezonderd (f : Art3_Feiten) : Bool := f.uitingBij.isSome

/-- Art. 3 lid 2, tweede zin: de burgemeester voegt (zo nodig) voorschriften en beperkingen toe
aan die van Wom art. 5 lid 1, of geeft aanwijzingen. -/
@[artikel "3" 2]
def art3_lid2_bevoegd : Gemeentewet.Orgaan := .burgemeester

/-- Art. 3 lid 3 met art. 5a lid 2: de burgemeester kan ontheffing verlenen, alleen voor
andere gevallen dan lid 2, voor de tijd na 13 uur, en niet in een door GS aangewezen gemeente. -/
@[artikel "3" 3]
def art3_lid3_ontheffingMogelijk (f : Art3_Feiten) : Bool :=
  !art3_lid2_uitgezonderd f && !voor13 f.tijdstip && !f.provincie.geenOntheffingen

@[artikel "3" 3]
def art3_lid3_ontheffingsorgaan : Gemeentewet.Orgaan := .burgemeester

/-- Art. 3 met art. 5a: overtreding van het verbod. Een ontheffing telt alleen als de
burgemeester haar kon verlenen. -/
@[artikel "3"]
def art3_overtreding (f : Art3_Feiten) : Bool :=
  art3_lid1_verboden f && !art3_lid2_uitgezonderd f &&
    !(f.ontheffing && art3_lid3_ontheffingMogelijk f) && !f.provincie.traditie

/-- Voor 13 uur helpt geen ontheffing tegen art. 3. -/
theorem art3_voor13_geenOntheffing (f : Art3_Feiten) (h : voor13 f.tijdstip = true) :
    art3_overtreding { f with ontheffing := true } =
      art3_overtreding { f with ontheffing := false } := by
  simp [art3_overtreding, art3_lid3_ontheffingMogelijk, art3_lid1_verboden,
    art3_lid2_uitgezonderd, h]

/-- De Zondagswet "voorziet" in een geluidssituatie (APV 4:6 lid 3, 5:32 lid 3) als het
verbod van art. 3 lid 1 haar regelt: zondag in de zin van art. 1 lid 1 en hoorbaar op meer dan
200 meter. Strikte noodzaak, de uitzondering van lid 2, ontheffing en tradities horen bij het
stelsel van art. 3 en nemen het voorzien niet weg. Zie de README. -/
@[artikel "3"]
def art3_voorziet (f : Art3_Feiten) : Bool :=
  art1_lid1_zondag f.tijdstip && decide (200 < f.hoorbaarTotMeter)

/-! ## Art. 4: openbare vermakelijkheden -/

/-- Art. 4 lid 4: wat geen beletselen voor de viering of verstoring van de zondagsrust kan
opleveren, is bij AMvB uitgezonderd: art. 1 van het Besluit van 27 november 1953
(`BesluitArt4Lid4Zondagswet`). De invoer is `some b` als er een openbare vermakelijkheid in de
gewone betekenis is, met de kenmerken `b`. De wet omschrijft dat begrip niet; dat blijft dus een
feit. -/
@[artikel "4" 4]
def art4_lid4_openbareVermakelijkheid
    (vermakelijkheid : Option BesluitArt4Lid4Zondagswet.Bijeenkomst) : Bool :=
  vermakelijkheid.any fun b => !BesluitArt4Lid4Zondagswet.art1_uitgezonderd b

/-- Een kermis op het plein is een openbare vermakelijkheid in de zin van de wet; een concert met
cultureel doel in een zaal niet. -/
example :
    art4_lid4_openbareVermakelijkheid (some {}) = true ∧
    art4_lid4_openbareVermakelijkheid (some ⟨.concert, true, true⟩) = false := by decide

@[artikel "4" 4]
def art4_lid4_regelgever : Orgaan := .kroon

/-- Feiten bij art. 4. -/
@[artikel "4"]
structure Art4_Feiten where
  tijdstip : Tijdstip
  /-- Een openbare vermakelijkheid in de zin van de wet (`art4_lid4_openbareVermakelijkheid`). -/
  openbareVermakelijkheid : Bool
  /-- Houden, gelegenheid geven of deelnemen. -/
  betrokken : Bool := true
  /-- Lid 2: de raad heeft bij verordening deze vermakelijkheid ook na 13 uur verboden. -/
  verbodNa13BijVerordening : Bool := false
  /-- Lid 3: de burgemeester heeft ontheffing verleend. -/
  ontheffing : Bool := false
  provincie : Art5a_Aanwijzingen := {}
  deriving DecidableEq, Repr

/-- Art. 4 lid 1: geen openbare vermakelijkheden op zondag voor 13 uur. -/
@[artikel "4" 1]
def art4_lid1_verboden (f : Art4_Feiten) : Bool :=
  art1_lid1_zondag f.tijdstip && voor13 f.tijdstip && f.openbareVermakelijkheid && f.betrokken

/-- Art. 4 lid 2: het verbod dat de raad voor na 13 uur kan vaststellen. -/
@[artikel "4" 2]
def art4_lid2_verboden (f : Art4_Feiten) : Bool :=
  art1_lid1_zondag f.tijdstip && !voor13 f.tijdstip && f.openbareVermakelijkheid &&
    f.verbodNa13BijVerordening && f.betrokken

@[artikel "4" 2]
def art4_lid2_regelgever : Gemeentewet.Orgaan := .raad
@[artikel "4" 3]
def art4_lid3_ontheffingsorgaan : Gemeentewet.Orgaan := .burgemeester

/-- Art. 4 met art. 5a lid 2: overtreding van lid 1 of het verbod krachtens lid 2, zonder
geldige ontheffing. Anders dan art. 3 lid 3 kent art. 4 lid 3 geen tijdsgrens: ook voor 13 uur
kan de burgemeester ontheffing geven. -/
@[artikel "4"]
def art4_overtreding (f : Art4_Feiten) : Bool :=
  (art4_lid1_verboden f || art4_lid2_verboden f) &&
    !(f.ontheffing && !f.provincie.geenOntheffingen)

/-- Zondagswet "voorziet" in een vermakelijkheid als art. 4 lid 1 of een verbod krachtens lid 2
haar regelt. -/
@[artikel "4"]
def art4_voorziet (f : Art4_Feiten) : Bool :=
  art1_lid1_zondag f.tijdstip && f.openbareVermakelijkheid &&
    (voor13 f.tijdstip || f.verbodNa13BijVerordening)

/-- Art. 3 lid 3 en art. 4 lid 3 verschillen: een vermakelijkheid om 11.00 uur kan ontheffing
krijgen, het gerucht ervan (hoorbaar op 300 meter) niet. -/
theorem art3_art4_ontheffingVerschil :
    let t : Tijdstip := { zondag := true, minuut := 11 * 60 }
    art4_overtreding { tijdstip := t, openbareVermakelijkheid := true, ontheffing := true } =
      false ∧
    art3_overtreding { tijdstip := t, hoorbaarTotMeter := 300, ontheffing := true } = true := by
  decide

/-! ## Art. 5: optochten en bijeenkomsten -/

/-- Het soort optocht of bijeenkomst bij art. 5. -/
@[artikel "5"]
inductive Art5_Soort where
  /-- Een Wom-manifestatie (samenkomst tot belijden, vergadering of betoging). -/
  | manifestatie (m : WetOpenbareManifestaties.Manifestatie)
  /-- Lid 2 onder b: een wandeltocht, met of zonder muziek. -/
  | wandeltocht (metMuziek : Bool)
  | overig
  deriving DecidableEq, Repr

/-- Art. 5 lid 2: uitgezonderd zijn samenkomsten tot het belijden van godsdienst of
levensovertuiging (a) en wandeltochten zonder muziek (b). -/
@[artikel "5" 2]
def art5_lid2_uitgezonderd : Art5_Soort → Bool
  | .manifestatie .godsdienstigeOfLevensbeschouwelijkeSamenkomst => true
  | .wandeltocht metMuziek => !metMuziek
  | _ => false

/-- Feiten bij art. 5. -/
@[artikel "5"]
structure Art5_Feiten where
  tijdstip : Tijdstip
  /-- Op een openbare plaats. De wet definieert die niet; de Wom-definitie
  (`WetOpenbareManifestaties.art1_openbarePlaats`) ligt voor de hand. -/
  openbarePlaats : Bool
  soort : Art5_Soort
  /-- Houden, gelegenheid geven of deelnemen. -/
  betrokken : Bool := true
  provincie : Art5a_Aanwijzingen := {}
  deriving DecidableEq, Repr

/-- Art. 5 lid 1 en 2 met art. 5a lid 1: overtreding. Art. 5 kent geen ontheffing. -/
@[artikel "5"]
def art5_overtreding (f : Art5_Feiten) : Bool :=
  art1_lid1_zondag f.tijdstip && voor13 f.tijdstip && f.openbarePlaats && f.betrokken &&
    !art5_lid2_uitgezonderd f.soort && !f.provincie.traditie

/-- Art. 5 lid 3: voor samenkomsten (lid 2 onder a) voegt de burgemeester voorschriften en
beperkingen over tijd, plaats en duur toe aan die van Wom art. 5 lid 1. -/
@[artikel "5" 3]
def art5_lid3_bevoegd : Gemeentewet.Orgaan := .burgemeester

/-- De uitzondering van art. 3 lid 2 geldt alleen voor een "geoorloofde" manifestatie. Een manifestatie die art. 5 verbiedt, is dat
niet; haar uitingen vallen dan gewoon onder art. 3 lid 1. Levert het veld `Art3_Feiten.uitingBij`. Of de manifestatie om een
andere reden ongeoorloofd is, zoals een verbod van de burgemeester, is hier niet meegenomen. -/
@[artikel "3" 2]
def art3_lid2_geoorloofd (f : Art5_Feiten) : Option WetOpenbareManifestaties.Manifestatie :=
  match f.soort with
  | .manifestatie m => if art5_overtreding f then none else some m
  | _ => none

/-- Art. 3 lid 2 en art. 5 lid 2 noemen niet dezelfde manifestaties. Een betoging op een openbare plaats op zondag om 10.00 uur is
verboden, en haar geluid daarom ook. Een kerkdienst in de open lucht mag dan wel, met haar geluid. Vanaf 13.00 uur mag ook
de betoging. -/
theorem art5_betogingVerboden :
    let f (uur : Nat) (m : WetOpenbareManifestaties.Manifestatie) : Art5_Feiten :=
      { tijdstip := { zondag := true, minuut := uur * 60 }, openbarePlaats := true, soort := .manifestatie m }
    let geluid (f : Art5_Feiten) : Art3_Feiten :=
      { tijdstip := f.tijdstip, hoorbaarTotMeter := 500, uitingBij := art3_lid2_geoorloofd f }
    (art5_overtreding (f 10 .betoging) = true ∧ art3_overtreding (geluid (f 10 .betoging)) = true) ∧
      (art5_overtreding (f 10 .godsdienstigeOfLevensbeschouwelijkeSamenkomst) = false ∧
        art3_overtreding (geluid (f 10 .godsdienstigeOfLevensbeschouwelijkeSamenkomst)) = false) ∧
      (art5_overtreding (f 13 .betoging) = false ∧ art3_overtreding (geluid (f 13 .betoging)) = false) := by
  decide

/-- Art. 5 lid 1 beperkt het betogingsrecht van art. 9 Grondwet bij de wet, maar om de
zondagsrust te beschermen. Dat is geen doel uit art. 9 lid 2 (gezondheid, verkeer,
wanordelijkheden): de regel past niet in art. 9 lid 2. Art. 120 Grondwet verbiedt de rechter
een wet daaraan te toetsen. -/
theorem art5_buitenGrondwetArt9 :
    Grondwet.art9_lid2_regelToegestaan { grondslag := .wet, doel := none } = false := rfl

/-! ## Art. 6: arbeid -/

/-- Art. 6: verboden op zondag zonder genoegzame reden de openbare rust door arbeid in beroep
of bedrijf te verstoren. -/
@[artikel "6"]
def art6_verboden (t : Tijdstip) (arbeidInBeroepOfBedrijf verstoortOpenbareRust
    genoegzameReden : Bool) : Bool :=
  art1_lid1_zondag t && arbeidInBeroepOfBedrijf && verstoortOpenbareRust && !genoegzameReden

/-! ## Hoe de verboden zich verhouden -/

/-- Art. 1 lid 2 en art. 7 lid 4: op Goede Vrijdag, tweede Paas-, Pinkster- en Kerstdag, Nieuwjaarsdag en een dag die de raad noemt,
geldt alleen art. 2, met de maatregelen van lid 2. Hard geluid elders (art. 3) en arbeid (art. 6) zijn dan niet verboden. -/
theorem art2_alleenArt2OpOverigeDagen (t : Tijdstip) (hz : art1_lid1_zondag t = false)
    (hd : t.feestdagen ≠ [] ∨ t.aangewezenArt7Lid4 = true) (meter : Nat) :
    art2_lid1_verboden { tijdstip := t, nabijKerk := true, geruchtVerwekt := true, godsdienstoefeningGehinderd := true } =
        true ∧
      art2_lid2_grondVoorMaatregel t true true = true ∧
      art3_lid1_verboden { tijdstip := t, hoorbaarTotMeter := meter } = false ∧
      art6_verboden t true true false = false := by
  have h2 : art1_lid2_zondagVoorArt2 t = true := by
    rcases hd with hd | hd
    · cases hf : t.feestdagen <;> simp_all [art1_lid2_zondagVoorArt2]
    · simp [art1_lid2_zondagVoorArt2, hd]
  simp [art2_lid1_verboden, art2_lid2_grondVoorMaatregel, art3_lid1_verboden, art6_verboden, h2, hz]

/-- Art. 2 lid 1 vult art. 3 lid 1 aan: bij een kerk is ook geluid verboden dat maar 200 meter draagt, en ook na 13 uur, als het de
dienst hindert. Is het strikt noodzakelijk, dan mag het volgens beide artikelen. -/
theorem art2_strengerDanArt3 (minuut : Nat) :
    let t : Tijdstip := { zondag := true, minuut := minuut }
    let bijKerk : Art2_Feiten :=
      { tijdstip := t, nabijKerk := true, geruchtVerwekt := true, godsdienstoefeningGehinderd := true }
    art3_lid1_verboden { tijdstip := t, hoorbaarTotMeter := 200 } = false ∧
      art3_lid1_verboden { tijdstip := t, hoorbaarTotMeter := 201 } = true ∧
      art2_lid1_verboden bijKerk = true ∧
      art2_lid1_verboden { bijKerk with striktNoodzakelijk := true } = false ∧
      art2_lid1_verboden { bijKerk with godsdienstoefeningGehinderd := false } = false := by
  simp [art3_lid1_verboden, art2_lid1_verboden, art1_lid1_zondag, art1_lid2_zondagVoorArt2]

/-- Art. 6: op zondag en op Hemelvaartsdag is werk dat de rust verstoort verboden, de hele dag, tenzij er een genoegzame reden is.
Werk dat de rust niet verstoort, mag. -/
theorem art6_hemelvaartsdag (minuut : Nat) :
    let t : Tijdstip := { zondag := false, feestdagen := [.hemelvaartsdag], minuut := minuut }
    art6_verboden t true true false = true ∧ art6_verboden t true true true = false ∧
      art6_verboden t true false false = false := by
  simp [art6_verboden, art1_lid1_zondag, Feestdag.voorDeHeleWet]

/-! ## Samenhang met de Winkeltijdenwet -/

/-- De Zondagswet-feestdagen als dagen van Wtw art. 2 lid 1 onder b. -/
def Feestdag.winkeltijdenwet : Feestdag → Winkeltijdenwet.Feestdag
  | .hemelvaartsdag => .hemelvaartsdag
  | .eersteKerstdag => .eersteKerstdag
  | .tweedePaasdag => .tweedePaasdag
  | .tweedePinksterdag => .tweedePinksterdag
  | .tweedeKerstdag => .tweedeKerstdag
  | .goedeVrijdag => .goedeVrijdag
  | .nieuwjaarsdag => .nieuwjaarsdag

/-- Hetzelfde tijdstip in de Winkeltijdenwet. -/
def Tijdstip.winkeltijdenwet (t : Tijdstip) : Winkeltijdenwet.Tijdstip :=
  { zondag := t.zondag, feestdagen := t.feestdagen.map Feestdag.winkeltijdenwet,
    minuut := t.minuut }

/-- Wat de Zondagswet voor de hele wet als zondag behandelt (art. 1 lid 1), is ook een dag
waarop winkels de hele dag dicht moeten (Wtw art. 2 lid 1). -/
theorem art1_lid1_winkelsDicht (t : Tijdstip) (h : art1_lid1_zondag t = true) :
    Winkeltijdenwet.art2_lid1_gesloten t.winkeltijdenwet = true := by
  simp only [art1_lid1_zondag, Bool.or_eq_true, List.any_eq_true] at h
  simp only [Winkeltijdenwet.art2_lid1_gesloten, Winkeltijdenwet.art2_lid1_verboden, List.any_cons,
    Winkeltijdenwet.art2_geldt, Winkeltijdenwet.art2_lid1a, Winkeltijdenwet.art2_lid1b,
    Tijdstip.winkeltijdenwet, List.any_map, Bool.or_eq_true, List.any_eq_true]
  rcases h with h | ⟨f, hf, hv⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨f, hf, ?_⟩)
    cases f <;> simp_all [Feestdag.voorDeHeleWet, Feestdag.winkeltijdenwet,
      Winkeltijdenwet.Feestdag.vanaf]

/-- Voor art. 2 (lid 2) is dat niet zo: op Goede Vrijdag om 10.00 uur geldt het verbod van
gerucht bij kerken, terwijl winkels open mogen. -/
theorem art1_lid2_winkelsOpen :
    let t : Tijdstip := { zondag := false, feestdagen := [.goedeVrijdag], minuut := 10 * 60 }
    art1_lid2_zondagVoorArt2 t = true ∧
      Winkeltijdenwet.art2_lid1_gesloten t.winkeltijdenwet = false := by decide

end Wetgeving.Zondagswet
