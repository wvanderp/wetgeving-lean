import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H02.Kentekens
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H06.Vaarregels
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H04.Geluidsseinen

/-!
# Binnenvaartpolitiereglement, art. 6.23–6.33: veerponten, kunstwerken en slecht zicht

Bron en keuzes: zie `Vaarregels`.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-! ## Afdeling IV: veerponten (art. 6.23) -/

/-- Art. 6.23 lid 1: een veerpont vertrekt, keert of steekt over na zich te hebben vergewist dat
het veilig kan. Lid 2: hij mag medewerking verlangen van een groot schip. Lid 3: een klein schip
verleent voorrang aan een vertrekkende, kerende of overstekende veerpont. -/
@[artikel "6.23" 1]
def art6_23 (veerpontManoeuvreert anderGroot : Bool) : Uitkomst :=
  if !veerpontManoeuvreert then .geenRegel
  else if anderGroot then .geenRegel  -- lid 2: medewerking, geen voorrang
  else .tweedeVerleent

/-- Bevinding: tegenover een groot schip heeft een veerpont geen voorrang, alleen een recht op
medewerking (lid 2); art. 6.13, 6.14, 6.16 en 6.17 gelden niet voor en tegenover veerponten. Hoe
een groot schip en een overstekende veerpont elkaar passeren, regelt alleen art. 6.03 lid 6 en 7.
-/
theorem art6_23_grootSchip : art6_23 true true = .geenRegel := rfl

/-! ## Afdeling V: bruggen, stuwen en sluizen -/

/-- Art. 6.24 lid 2: A.10 verbiedt buiten de borden te varen; D.2 beveelt aan erbinnen te
blijven. -/
@[artikel "6.24" 2]
def art6_24_lid2_overtreding (tekenA10 buitenBegrenzing : Bool) : Bool := tekenA10 && buitenBegrenzing

/-- Art. 6.25: een vaste brug (ook het vaste deel van een brug, lid 3). Lid 1: niet door een
opening met A.1. Lid 2: D.1a of D.1b raadt de opening aan; bij D.1b is de doorvaart uit de
tegengestelde richting verboden. -/
@[artikel "6.25"]
inductive BrugTeken where
  | A1 | D1a | D1b | geen
  deriving DecidableEq, Repr

@[artikel "6.25"]
def art6_25_doorvaartVerboden (t : BrugTeken) (vanTegengesteldeZijdeVanD1b : Bool) : Bool :=
  t == .A1 || (t == .D1b && vanTegengesteldeZijdeVanD1b)

/-- Art. 6.26 lid 4 en 6.28a lid 1–2: de lichten bij een beweegbare brug of sluis. -/
@[artikel "6.26" 4]
inductive Seinbeeld where
  /-- a: twee rode vaste lichten boven elkaar (A.1). -/
  | tweeRood
  /-- b: één rood vast licht (A.1). -/
  | eenRood
  /-- c: rood met daaronder groen (A.11). -/
  | roodBovenGroen
  /-- d: één groen vast licht (E.1). -/
  | eenGroen
  /-- e: twee groene vaste lichten boven elkaar. -/
  | tweeGroen
  /-- f: rood met daaronder groen flikkerlicht (A.11.1); alleen bij bruggen. -/
  | roodBovenGroenFlikker
  deriving DecidableEq, Repr

/-- De betekenis van een seinbeeld. -/
structure Betekenis where
  doorvaren : Bool
  /-- De brug of sluis wordt bediend. -/
  bediend : Bool
  /-- Doorvaren wordt aanstonds toegestaan. -/
  aanstonds : Bool := false
  /-- Doorvaart in beide richtingen. -/
  beideRichtingen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6.26 lid 4 onder a–f: beweegbare brug. -/
@[artikel "6.26" 4]
def art6_26_lid4 (s : Seinbeeld) (kanNietMeerStilhouden : Bool) : Betekenis :=
  match s with
  | .tweeRood => { doorvaren := false, bediend := false }
  | .eenRood => { doorvaren := false, bediend := true }
  | .roodBovenGroen => { doorvaren := false, bediend := true, aanstonds := true }
  | .eenGroen => { doorvaren := true, bediend := true }
  | .tweeGroen => { doorvaren := true, bediend := false, beideRichtingen := true }
  | .roodBovenGroenFlikker => { doorvaren := kanNietMeerStilhouden, bediend := true }

/-- Art. 6.28a lid 1: invaren van een sluis. -/
@[artikel "6.28a" 1]
def art6_28a_lid1 : Seinbeeld → Option Betekenis
  | .tweeRood => some { doorvaren := false, bediend := false }
  | .eenRood => some { doorvaren := false, bediend := true }
  | .roodBovenGroen => some { doorvaren := false, bediend := true, aanstonds := true }
  | .eenGroen => some { doorvaren := true, bediend := true }
  | .tweeGroen => some { doorvaren := true, bediend := false, beideRichtingen := true }
  | .roodBovenGroenFlikker => none

/-- Brug en sluis gebruiken dezelfde seinbeelden met dezelfde betekenis, behalve het groene
flikkerlicht dat alleen bij bruggen voorkomt. -/
theorem art6_26_6_28a_gelijk (s : Seinbeeld) (h : s ≠ .roodBovenGroenFlikker) :
    art6_28a_lid1 s = some (art6_26_lid4 s false) := by
  cases s <;> first | rfl | exact absurd rfl h

/-- Art. 6.28a lid 2: uitvaren van een sluis: één rood verbiedt, één groen staat toe. -/
@[artikel "6.28a" 2]
def art6_28a_lid2_uitvarenToegestaan (eenGroen : Bool) : Bool := eenGroen

/-- Art. 6.26 lid 4 onder g en h: met een of twee gele lichten boven de doorvaartopening bij
seinbeeld a, b of c mogen schepen van beperkte hoogte toch door (D.1a, D.1b: bij twee gele
lichten niet uit de andere richting). -/
@[artikel "6.26" 4]
def art6_26_lid4_gh (s : Seinbeeld) (geleLichten : Nat) (beperkteHoogte vanAndereRichting :
    Bool) : Bool :=
  (s == .tweeRood || s == .eenRood || s == .roodBovenGroen) && beperkteHoogte &&
    (geleLichten == 1 || (geleLichten == 2 && !vanAndereRichting))

/-- Bevinding: art. 6.26 lid 4 onder e verwijst voor twee groene lichten naar "tekens E 1, G2";
"G2" is geen teken maar de rubriek "Beweegbare bruggen" van bijlage 7 onder G. -/
theorem art6_26_tweeGroen : (art6_26_lid4 .tweeGroen false).beideRichtingen = true := rfl

/-- Art. 6.26 lid 3 en 6.28 lid 1–10: gedrag bij het naderen van, op de wachtplaats van en in een
beweegbare brug of sluis. -/
@[artikel "6.26" 3]
structure KunstwerkGedrag where
  /-- 6.26 lid 3 onder a, 6.28 lid 3: uitluisteren op het kanaal van brug of sluis (met
  marifoon). -/
  uitluisteren : Bool
  /-- 6.26 lid 3 onder b, 6.28 lid 1: snelheid verminderen. -/
  snelheidVerminderd : Bool
  /-- Stilhouden voor het teken B.5 als het niet (onmiddellijk) mag of wil doorvaren. -/
  stilVoorB5 : Bool
  /-- 6.26 lid 3 onder c, 6.28 lid 6: niet voorbijlopen (bij een brug tenzij op aanwijzing). -/
  voorbijgelopen : Bool := false
  aanwijzingVoorbijlopen : Bool := false
  /-- 6.26 lid 3 onder e, 6.28 lid 10: geen brandstof innemen zonder toestemming. -/
  brandstofZonderToestemming : Bool := false
  /-- 6.26 lid 2, 6.28 lid 2: geen ligplaats op de wachtplaats anders dan om te wachten. -/
  ligplaatsAndersDanWachten : Bool := false
  deriving DecidableEq, Repr

@[artikel "6.26", artikel "6.28"]
def art6_26_28_nageleefd (marifoonAanBoord moetStilhouden isBrug : Bool) (g : KunstwerkGedrag) :
    Bool :=
  (!marifoonAanBoord || g.uitluisteren) && g.snelheidVerminderd &&
    (!moetStilhouden || g.stilVoorB5) &&
    (!g.voorbijgelopen || (isBrug && g.aanwijzingVoorbijlopen)) &&
    !g.brandstofZonderToestemming && !g.ligplaatsAndersDanWachten

/-- Art. 6.26 lid 6 en 6.28 lid 4: het verzoek om bediening (lang, kort, lang) of roepen; niet
herhalen als de bevoegde autoriteit te kennen heeft gegeven het te hebben gehoord. -/
@[artikel "6.26" 6]
def art6_26_lid6_herhalenToegestaan (gehoordBevestigd : Bool) : Bool := !gehoordBevestigd

theorem art6_26_lid6_sein : Geluidssein.verzoekBrugOfSluis.patroon = [.lang, .kort, .lang] := rfl

/-- Art. 6.27: een stuw. Lid 1: niet door een opening met A.1; lid 2: alleen door een opening met
aan weerszijden E.1; lid 3: of onder een brug met D.1a/D.1b. -/
@[artikel "6.27"]
def art6_27_doorvaartToegestaan (a1 e1BeideZijden : Bool) (brugteken : BrugTeken)
    (vanTegengesteldeZijdeVanD1b : Bool) : Bool :=
  !a1 && (e1BeideZijden || brugteken == .D1a ||
    (brugteken == .D1b && !vanTegengesteldeZijdeVanD1b))

/-! ### Art. 6.28: schutten -/

/-- Art. 6.28 lid 5: de volgorde van invaren is die van aankomst op de wachtplaats; een klein
schip vaart na de grote schepen. Art. 6.28b: voorschutting voor schepen van toezicht,
opsporing en brandweer in spoed, en voor schepen met dat recht van de bevoegde autoriteit, als
zij de rode wimpel voeren. -/
@[artikel "6.28" 5]
structure Wachtend where
  aankomst : Nat
  groot : Bool
  voorschutting : Bool := false
  deriving DecidableEq, Repr

/-- `a` mag voor `b` de sluis invaren. -/
@[artikel "6.28" 5]
def art6_28_lid5_eerder (a b : Wachtend) : Bool :=
  if a.voorschutting != b.voorschutting then a.voorschutting
  else if a.groot != b.groot then a.groot
  else decide (a.aankomst < b.aankomst)

/-- Een klein schip dat eerder kwam, wacht op een later groot schip waarmee het wordt geschut. -/
example : art6_28_lid5_eerder ⟨1, false, false⟩ ⟨2, true, false⟩ = false := rfl

/-- Een schip, duwstel of gekoppeld samenstel bij een sluis, naar de blauwe tekens die het voert (art. 3.14). -/
@[artikel "6.28"]
structure Sluisschip where
  /-- Het aantal blauwe kegels of lichten (0–3). -/
  blauw : Nat
  /-- Lid 13: een passagiersschip met passagiers aan boord. -/
  passagiersAanBoord : Bool := false
  /-- Art. 3.14 lid 7: met certificaat van goedkeuring en voldoend aan de eisen van lid 1. -/
  certificaatLid7 : Bool := false
  /-- Lid 12 onder c en lid 15: van een categorie die bij ministeriële regeling is aangewezen. Dat is de Regeling gemengd afmeren. -/
  aangewezenCategorie : Bool := false
  deriving DecidableEq, Repr

/-- Waar de schepen liggen. -/
@[artikel "6.28" 11]
inductive Sluisplaats where
  | inSluis | wachtplaats
  deriving DecidableEq, Repr

/-- Art. 6.28 lid 11: de zijwaartse afstand tot een schip met zoveel blauwe tekens. In de sluis noemt lid 11 alleen het schip met één teken; schepen met
meer tekens worden daar in beginsel alleen geschut (lid 14 en 16). -/
@[artikel "6.28" 11]
def art6_28_lid11_afstand : Sluisplaats → Nat → Meter
  | _, 0 => 0
  | _, 1 => 10
  | .inSluis, _ => 0
  | .wachtplaats, 2 => 50
  | .wachtplaats, _ => 100

/-- Art. 6.28 lid 12: `schip` hoeft de afstand tot `ander` niet aan te houden. Onder a en b: bij één teken, voor een schip dat ook één teken voert of het
certificaat van art. 3.14 lid 7 heeft. Onder c: voor een aangewezen categorie, op een daarvoor aangewezen plaats. Nooit op de wachtplaats bij een schip
met drie tekens. -/
@[artikel "6.28" 12]
def art6_28_lid12_vrij (p : Sluisplaats) (aangewezenPlaats : Bool) (schip ander : Sluisschip) : Bool :=
  !(p == .wachtplaats && decide (3 ≤ ander.blauw)) &&
    ((ander.blauw == 1 && (schip.blauw == 1 || schip.certificaatLid7)) || (aangewezenPlaats && schip.aangewezenCategorie))

/-- Art. 6.28 lid 11 en 12: de zijwaartse afstand die `schip` tot `ander` aanhoudt. -/
@[artikel "6.28" 11, artikel "6.28" 12]
def art6_28_minAfstand (p : Sluisplaats) (aangewezenPlaats : Bool) (schip ander : Sluisschip) : Meter :=
  if art6_28_lid12_vrij p aangewezenPlaats schip ander then 0 else art6_28_lid11_afstand p ander.blauw

/-- **Bij ontplofbare stoffen blijft de 100 m op de wachtplaats altijd staan**, ook waar gemengd afmeren mag. -/
theorem art6_28_drieBlauwWachtplaats (aangewezen : Bool) (s a : Sluisschip) (h : a.blauw = 3) :
    art6_28_minAfstand .wachtplaats aangewezen s a = 100 := by
  simp [art6_28_minAfstand, art6_28_lid12_vrij, art6_28_lid11_afstand, h]

/-- Art. 6.28 lid 13–16: `x` mag samen met `y` worden geschut, bekeken vanuit de tekens van `x`. Lid 13: met één teken niet samen met passagiers. Lid 14
en 15: met twee tekens alleen als beide schepen van een aangewezen categorie zijn, in een aangewezen sluis, en ook dan niet met passagiers. Lid 16: met
drie tekens nooit. -/
@[artikel "6.28" 13, artikel "6.28" 14, artikel "6.28" 15, artikel "6.28" 16]
def art6_28_magMet (aangewezenSluis : Bool) (x y : Sluisschip) : Bool :=
  match x.blauw with
  | 0 => true
  | 1 => !y.passagiersAanBoord
  | 2 => aangewezenSluis && x.aangewezenCategorie && y.aangewezenCategorie && !y.passagiersAanBoord
  | _ => false

/-- Art. 6.28 lid 13–16: twee schepen mogen samen worden geschut. Elk lid richt zich tot beide schepen. -/
@[artikel "6.28" 13, artikel "6.28" 14, artikel "6.28" 15, artikel "6.28" 16]
def art6_28_samenSchutten (aangewezenSluis : Bool) (a b : Sluisschip) : Bool :=
  art6_28_magMet aangewezenSluis a b && art6_28_magMet aangewezenSluis b a

vereist RegelingGemengdAfmeren art "2" lid 1 voor art6_28_samenSchutten omdat "lid 15: de aangewezen categorieën schepen"

/-- Het maakt niet uit welk schip het eerst wordt genoemd. -/
theorem art6_28_samenSchutten_symm (s : Bool) (a b : Sluisschip) : art6_28_samenSchutten s a b = art6_28_samenSchutten s b a :=
  Bool.and_comm ..

/-- **Een schip met ontplofbare stoffen gaat altijd alleen de sluis in.** -/
theorem art6_28_drieBlauw (s : Bool) (a b : Sluisschip) (h : a.blauw = 3) : art6_28_samenSchutten s a b = false := by
  simp [art6_28_samenSchutten, art6_28_magMet, h]

/-- **Passagiers gaan nooit samen met gevaarlijke stoffen door de sluis**, ook niet waar gemengd schutten mag. -/
theorem art6_28_passagiers (s : Bool) (a b : Sluisschip) (ha : 1 ≤ a.blauw) (hb : b.passagiersAanBoord = true) :
    art6_28_samenSchutten s a b = false := by
  have : art6_28_magMet s a b = false := by
    unfold art6_28_magMet
    split
    · omega
    · simp [hb]
    · simp [hb]
    · rfl
  simp [art6_28_samenSchutten, this]

/-- **Een leeg passagiersschip mag sinds juli 2025 wel mee met een schip met één blauwe kegel.** Twee blauwe kegels gaan alleen samen met een ander als
de sluis is aangewezen en beide schepen onder de ministeriële regeling vallen. -/
theorem art6_28_leegEnGemengd :
    art6_28_samenSchutten false { blauw := 1 } { blauw := 0 } = true ∧
      art6_28_samenSchutten true { blauw := 2, aangewezenCategorie := true } { blauw := 0, aangewezenCategorie := true } = true ∧
      art6_28_samenSchutten false { blauw := 2, aangewezenCategorie := true } { blauw := 0, aangewezenCategorie := true } = false ∧
      art6_28_samenSchutten true { blauw := 2, aangewezenCategorie := true } { blauw := 0 } = false := by decide

/-- **Bevinding: op een aangewezen wachtplaats hoeft alleen het schip zonder tekens tot de aangewezen categorie te horen.** Lid 12 onder c stelt het schip
vrij dat afstand moet houden; over het schip met de tekens zegt het niets. Een gewoon vrachtschip mag dan letterlijk tegen een enkelwandige tanker met
twee kegels aan liggen, hoewel de Regeling gemengd afmeren zulke tankers uitsluit. Art. 7.07 kent dit gat niet, omdat lid 6 daar ook het schip met de
tekens afstand laat houden (zie `art7_07_beideAangewezen`). -/
theorem art6_28_lid12_eenzijdig :
    let vracht : Sluisschip := { blauw := 0, aangewezenCategorie := true }
    let tanker : Sluisschip := { blauw := 2 }
    art6_28_minAfstand .wachtplaats true vracht tanker = 0 ∧ art6_28_minAfstand .wachtplaats true tanker vracht = 0 ∧
      art6_28_minAfstand .wachtplaats false vracht tanker = 50 := by decide

/-- Art. 6.28 lid 18: een schip met het kenteken van art. 2.06 vaart de sluis niet in als er LNG buiten de installatie vrijkomt of dat tijdens het schutten
te verwachten is. -/
@[artikel "6.28" 18]
def art6_28_lid18_magInvaren (voertLngKenteken lngKomtVrij vrijkomenTeVerwachten : Bool) : Bool :=
  !voertLngKenteken || (!lngKomtVrij && !vrijkomenTeVerwachten)

/-- **Bevinding: lid 18 kijkt naar het bord, niet naar de brandstof.** Een lekkend schip op LNG dat in strijd met art. 2.06 geen bord voert, valt letterlijk
niet onder het verbod. Art. 1.04 (goed zeemanschap) vangt dat op. -/
theorem art6_28_lid18_zonderBord (v : Vaartuig) (h : v.vaartOpLng = true) :
    art2_06_nageleefd v none = false ∧ art6_28_lid18_magInvaren (none : Option LngKenteken).isSome true true = true := by
  simp [art2_06_nageleefd, art6_28_lid18_magInvaren, h]

/-- Art. 6.28 lid 7–9: in de sluis ankers voorgehaald, beperkte waterbeweging, binnen de
stopstrepen, goed gemeerd, alleen drijvend wrijfhout, geen water storten, geen voortstuwing na het
meren tot het uitvaren, een klein schip op afstand van een groot. Lid 19: verkeersaanwijzingen van
de bevoegde autoriteit gaan voor (en mogen van dit artikel afwijken). -/
@[artikel "6.28"]
structure Art6_28_InSluis where
  ankersVoorgehaald : Bool
  binnenStopstrepen : Bool
  goedGemeerd : Bool
  wrijfhoutDrijvend : Bool
  waterGestort : Bool := false
  voortstuwingNaMeren : Bool := false
  deriving DecidableEq, Repr

@[artikel "6.28" 7]
def art6_28_lid7_9_nageleefd (s : Art6_28_InSluis) : Bool :=
  s.ankersVoorgehaald && s.binnenStopstrepen && s.goedGemeerd && s.wrijfhoutDrijvend &&
    !s.waterGestort && !s.voortstuwingNaMeren

/-! ## Afdeling VI: slecht zicht (art. 6.29–6.33) -/

/-- Art. 6.29 lid 3: op de vaarwegen van bijlage 9 vaart een schip bij slecht zicht op radar; wie
dat niet kan, gaat op de dichtstbijzijnde geschikte plaats stilliggen. Lid 4: niet voor schepen die
bedrijfsmatig diensten verlenen aan zeeschepen en waarop een radar technisch niet kan. -/
@[artikel "6.29" 3]
def art6_29_lid3_moetOpRadar (slechtZicht bijlage9 dienstZeeschipZonderRadarMogelijk : Bool) :
    Bool :=
  slechtZicht && bijlage9 && !dienstZeeschipZonderRadarMogelijk

/-- Art. 6.30: alle varende schepen bij slecht zicht: aangepaste snelheid (lid 1), zo veel
mogelijk stuurboordszijde (lid 2; art. 6.04a en 6.05 gelden niet), stilliggen als het niet
veilig verder kan (lid 3) en dan het vaarwater zo veel mogelijk vrijmaken (lid 4). -/
@[artikel "6.30"]
def art6_30_nageleefd (aangepasteSnelheid stuurboordzijde veiligVerder stilgelegd vaarwaterVrij :
    Bool) : Bool :=
  aangepasteSnelheid && stuurboordzijde && (veiligVerder || (stilgelegd && vaarwaterVrij))

/-- Art. 6.30 lid 2: bij slecht zicht is het vragen om stuurboord op stuurboord voorbij te varen
(art. 6.04a) uitgesloten. -/
@[artikel "6.30" 2]
def art6_30_lid2_6_04aToegestaan (slechtZicht : Bool) : Bool := !slechtZicht

/-- Art. 6.31: een schip dat op een gevaarlijke plaats in of bij het vaarwater stilligt of is
vastgevaren (lid 4), geeft bij naderende schepen zijn positie per marifoon op of geeft een reeks
klokslagen, herhaald met tussenpozen van ten hoogste een minuut. Niet in een haven of op een
aangewezen ligplaats; in een duwstel alleen de duwboot; in een gekoppeld samenstel het
voortbewegende schip (bij twee motorschepen dat aan stuurboord). Lid 3: een zeegaand schip mag kort,
lang, kort geven. -/
@[artikel "6.31"]
def art6_31_plicht (gevaarlijkePlaats inHavenOfAangewezen naderendGemerkt voertTekenInSamenstel :
    Bool) : Bool :=
  gevaarlijkePlaats && !inHavenOfAangewezen && naderendGemerkt && voertTekenInSamenstel

@[artikel "6.31"]
def art6_31_toegestaneSeinen (zeegaand : Bool) : List Geluidssein :=
  [.stilliggendGevaarlijk] ++ (if zeegaand then [.stilliggendZeegaand] else [])

/-- Art. 6.32 lid 1: bemanning voor varen op radar: in de stuurhut een persoon met een radarpatent of specifieke radarvergunning én het
vaarbevoegdheidsbewijs, en een tweede persoon die voldoende op de hoogte is; bij een eenmansstuurstelling hoeft de tweede alleen beschikbaar te zijn
aan boord. Ontheffing mogelijk voor een niet-vrijvarende veerpont. -/
@[artikel "6.32" 1]
def art6_32_lid1_bemanning (radarInStuurhut : Option Radarkwalificatie) (vaarbevoegdheidsbewijs tweedeInStuurhut
    tweedeAanBoord eenmansstuurstelling ontheffingVeerpont : Bool) : Bool :=
  ontheffingVeerpont ||
    (radarInStuurhut.isSome && vaarbevoegdheidsbewijs &&
      (tweedeInStuurhut || (eenmansstuurstelling && tweedeAanBoord)))

/-- **Alleen in de stuurhut kan niet**, ook niet met een eenmansstuurstelling: er is altijd een tweede persoon aan boord, behalve met de ontheffing voor een
veerpont. -/
theorem art6_32_lid1_nooitAlleen (r : Option Radarkwalificatie) (bewijs eenmans : Bool) :
    art6_32_lid1_bemanning r bewijs false false eenmans false = false := by simp [art6_32_lid1_bemanning]

/-- Art. 6.32 lid 3 en 4 en 6.33 lid 1 onder c: wat een schip bij slecht zicht per marifoon
opgeeft. -/
@[artikel "6.32" 3]
inductive Positiemelding where
  | naam | positie | vaarrichting | categorie
  /-- Lid 3 en 4: een klein of snel schip geeft ook de zijde op waarnaar het uitwijkt. -/
  | uitwijkzijde
  deriving DecidableEq, Repr

@[artikel "6.32"]
def art6_32_melding (kleinOfSnel : Bool) : List Positiemelding :=
  [.naam, .positie, .vaarrichting, .categorie] ++ (if kleinOfSnel then [.uitwijkzijde] else [])

/-- Art. 6.32 lid 5: zonder marifooncontact geeft een op radar varend schip één lange stoot (een
veerpont lang en vier kort), zo dikwijls als nodig, en vermindert het snelheid en houdt het zo
nodig stil. Lid 6: in een duwstel of gekoppeld samenstel alleen het schip van de schipper. -/
@[artikel "6.32" 5]
def art6_32_lid5_sein (veerpont : Bool) : Geluidssein :=
  if veerpont then .opRadarVeerpont else .opRadarVarend

/-- Art. 6.33 lid 1: niet op radar varend: als mistsein één lange stoot, herhaald met
tussenpozen van ten hoogste een minuut (onder a); een uitkijk voorop binnen gezicht of gehoor van
de schipper of met spreekverbinding, niet bij een klein schip of veerpont (onder b); per marifoon
antwoorden en het voorbijvaren afspreken (onder c); zonder marifooncontact de oever aanhouden
of het vaarwater vrijmaken (onder d). Lid 3: een klein schip mag het mistsein geven. -/
@[artikel "6.33" 1]
def art6_33_lid1_uitkijkVereist (klein veerpont voorsteVanSamenstel : Bool) : Bool :=
  !klein && !veerpont && voorsteVanSamenstel

@[artikel "6.33" 1]
def art6_33_lid1_mistseinVerplicht (klein : Bool) : Bool := !klein

/-- Art. 6.33 lid 1 onder a en 12.07 lid 2: de grootste tussenpoos tussen mistseinen in seconden.
-/
@[artikel "6.33" 1]
def art6_33_maxTussenpoos (westerscheldeGestopt : Bool) : Nat :=
  if westerscheldeGestopt then 120 else 60

/-- Art. 6.33 lid 1 onder d: wat te doen bij een ander schip zonder marifooncontact. -/
@[artikel "6.33" 1]
inductive Art6_33_Handeling where
  | oeverAanhoudenEnZoNodigStilliggen
  | vaarwaterVrijmaken
  deriving DecidableEq, Repr

@[artikel "6.33" 1]
def art6_33_lid1d (nabijOever : Bool) : Art6_33_Handeling :=
  if nabijOever then .oeverAanhoudenEnZoNodigStilliggen else .vaarwaterVrijmaken

/-- Bevinding: bijlage 6 onder G.2 geeft een eigen mistsein voor een varende veerpont zonder
radar (een lange en vier korte stoten) met een verwijzing naar "6.33, lid 4", maar art. 6.33 heeft
geen vierde lid en noemt de veerpont alleen bij de uitkijk. De tekst van het reglement kent dus
alleen het algemene mistsein. -/
theorem art6_33_veerpontsein :
    bijlage6_verwijzing .zonderRadarVeerpont = ["6.33 lid 4"] ∧
      Geluidssein.zonderRadarVeerpont.patroon ≠ Geluidssein.zonderRadarVarend.patroon := by decide

end Wetgeving.Binnenvaartpolitiereglement
