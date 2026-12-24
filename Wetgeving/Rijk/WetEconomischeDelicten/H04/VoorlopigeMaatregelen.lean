import Wetgeving.Rijk.WetEconomischeDelicten.H02.Uitvoering
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek4.Schadevergoeding

/-!
# Wet op de economische delicten, titel IV: voorlopige maatregelen

Bron: BWBR0002063, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 28–32a. De termijnen lopen op de
echte kalender, met de correctie van de Algemene termijnenwet waar een laatste dag telt.
-/

namespace Wetgeving.WetEconomischeDelicten

/-! ## Art. 28 en 29: wie wat kan bevelen -/

/-- Wie de maatregel beveelt: de officier van justitie (art. 28) of het gerecht (art. 29). -/
inductive Bevelgever where
  | officierVanJustitie | gerecht
  deriving DecidableEq, Repr

/-- De voorlopige maatregelen van art. 28 lid 1 en 29 lid 1. -/
@[artikel "28" 1, artikel "29" 1]
inductive VoorlopigeMaatregel where
  | stillegging            -- 29 a
  | onderbewindstelling    -- 29 b
  | ontzeggingVanVoordelen -- 29 c
  | onthouding             -- 28 a, 29 d
  /-- Vatbare voorwerpen opslaan en bewaren op de plaats die het bevel aangeeft. -/
  | opslagVanVoorwerpen    -- 28 b, 29 e
  deriving DecidableEq, Repr

/-- De officier kan alleen de twee lichtste maatregelen bevelen, het gerecht alle vijf. -/
@[artikel "28" 1, artikel "29" 1]
def Bevelgever.kan : Bevelgever → VoorlopigeMaatregel → Bool
  | .gerecht, _ => true
  | .officierVanJustitie, .onthouding | .officierVanJustitie, .opslagVanVoorwerpen => true
  | .officierVanJustitie, _ => false

/-- De zaak waarin een voorlopige maatregel wordt overwogen. -/
structure VoorlopigeZaak where
  /-- Het vermoedelijk overtreden voorschrift. -/
  voorschrift : Voorschrift
  /-- "ernstige bezwaren" tegen de verdachte -/
  ernstigeBezwaren : Bool
  /-- De beschermde belangen "vereisen een onmiddellijk ingrijpen". -/
  onmiddellijkIngrijpenVereist : Bool
  /-- De behandeling ter terechtzitting is begonnen. -/
  zittingBegonnen : Bool := false
  /-- Art. 29: vordering van het openbaar ministerie. -/
  vorderingOM : Bool := false
  /-- Art. 29: de zaak wordt op de zitting van dit gerecht behandeld; dan kan het ook ambtshalve. -/
  opZittingVanGerecht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 28 lid 1 en 29 lid 1: kan de maatregel worden bevolen? Niet bij de lichte gevallen van art. 6 lid 3.
Art. 29 zegt "vóór de behandeling ter terechtzitting", maar laat het gerecht ook ambtshalve beslissen als de
zaak op zijn zitting wordt behandeld. Lezing hier: in dat geval ook tijdens de behandeling. -/
@[artikel "28" 1, artikel "29" 1]
def kanBevelen (z : VoorlopigeZaak) (g : Bevelgever) (m : VoorlopigeMaatregel) : Bool :=
  !z.voorschrift.categorieen.isEmpty && !art6_lid3_geldt z.voorschrift &&
  z.ernstigeBezwaren && z.onmiddellijkIngrijpenVereist && g.kan m && match g with
    | .officierVanJustitie => !z.zittingBegonnen
    | .gerecht => (z.vorderingOM && !z.zittingBegonnen) || z.opZittingVanGerecht

/-- Alles wat de officier kan bevelen, kan het gerecht op zijn vordering ook. -/
theorem art28_29_gerechtKanMeer (z : VoorlopigeZaak) (m : VoorlopigeMaatregel) (hv : z.vorderingOM = true)
    (h : kanBevelen z .officierVanJustitie m = true) : kanBevelen z .gerecht m = true := by
  simp only [kanBevelen, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h1, _⟩, h3⟩ := h
  exact ⟨⟨h1, rfl⟩, by simp_all⟩

/-- Art. 28 lid 2 en 29 lid 2: art. 10 lid 1 geldt ook hier. Bij een stillegging kan dus worden bevolen
bescheiden in te leveren of voorraden onder toezicht te verkopen. -/
@[artikel "28" 2, artikel "29" 2]
def art28_29_lid2_bevelMogelijk (m : VoorlopigeMaatregel) (_ : Art10_Bevel) : Bool := m == .stillegging

/-! ## De duur -/

/-- Een gegeven bevel. -/
structure Bevel where
  door : Bevelgever
  gegevenOp : Dag
  /-- Art. 29 lid 3: de verlenging, in maanden. -/
  verlenging : Option Nat := none
  /-- De dag waarop het bevel is ingetrokken of opgeheven. -/
  beeindigdOp : Option Dag := none
  /-- De dag waarop de einduitspraak in de zaak onherroepelijk is geworden. -/
  einduitspraakOnherroepelijkOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 29 lid 3: alleen een bevel van het gerecht kan worden verlengd, één keer en met ten hoogste zes
maanden. Art. 28 lid 3 kent geen verlenging. -/
@[artikel "28" 3, artikel "29" 3]
def Bevel.verlengingGeldig (b : Bevel) : Bool :=
  b.verlenging.all fun n => b.door == .gerecht && decide (n ≤ 6)

/-- De duur in maanden: zes, met een geldige verlenging erbij. -/
@[artikel "28" 3, artikel "29" 3]
def Bevel.maanden (b : Bevel) : Nat := 6 + if b.verlengingGeldig then b.verlenging.getD 0 else 0

/-- Art. 28 lid 3 en 29 lid 3: is het bevel op deze dag van kracht? Uiterlijk tot de einduitspraak
onherroepelijk is. -/
@[artikel "28" 3, artikel "29" 3]
def Bevel.vanKracht (b : Bevel) (d : Dag) : Bool :=
  decide (b.gegevenOp ≤ d) && decide (d < Kalender.maandenLater b.gegevenOp b.maanden) &&
    b.beeindigdOp.all (fun e => decide (d < e)) &&
    b.einduitspraakOnherroepelijkOp.all (fun e => decide (d < e))

/-- Een voorlopige maatregel duurt nooit langer dan een jaar, en van de officier niet langer dan zes
maanden. -/
theorem Bevel.maanden_grens (b : Bevel) :
    b.maanden ≤ 12 ∧ (b.door = .officierVanJustitie → b.maanden = 6) := by
  obtain ⟨g, op, v, e, o⟩ := b
  unfold Bevel.maanden Bevel.verlengingGeldig
  cases v with
  | none => simp
  | some n => cases g <;> simp <;> split <;> omega

/-! ## Wijzigen en opheffen -/

/-- Wie wijziging, opheffing of intrekking in gang zet. -/
inductive Wijziger where
  /-- De officier bij kennisgeving; alleen zijn eigen bevel van art. 28. -/
  | officierZelf
  | gerechtAmbtshalve
  | gerechtOpVorderingOM
  | gerechtOpVerzoekVerdachte
  deriving DecidableEq, Repr

/-- Art. 28 lid 3 en 29 lid 3: hoe een bevel gewijzigd of beëindigd kan worden. Art. 28 noemt een vordering van
het openbaar ministerie niet: de officier kan zijn bevel zelf wijzigen of intrekken. -/
@[artikel "28" 3, artikel "29" 3]
def kanWijzigen : Bevelgever → Wijziger → Bool
  | .officierVanJustitie, .gerechtOpVorderingOM => false
  | .officierVanJustitie, _ => true
  | .gerecht, .officierZelf => false
  | .gerecht, _ => true

/-- Art. 28 lid 3 en 29 lid 3: moet het gerecht de verdachte horen of behoorlijk oproepen? Niet als het meteen
doet wat hij vraagt of het bevel opheft (1°), en niet binnen twee maanden na een beslissing op een gelijk
verzoek (2°). -/
@[artikel "28" 3, artikel "29" 3]
def horenVereist (directVolgensVerzoekOfOpheffing : Bool) (vorigeBeslissing : Option Dag) (nu : Dag) :
    Bool :=
  !directVolgensVerzoekOfOpheffing &&
    vorigeBeslissing.all fun d => decide (Kalender.maandenLater d 2 ≤ nu)

/-- Art. 28 lid 3 en 29 lid 3, slot: het gerecht beslist binnen vijf dagen na indiening van het verzoek. -/
@[artikel "28" 3, artikel "29" 3]
def beslistermijnVerzoek (ingediend : Dag) : Option Dag :=
  AlgemeneTermijnenwet.einddag ingediend (.dagen 5)

/-! ## Art. 30–31: beroep, cassatie en uitvoering -/

/-- Wie in beroep gaat. -/
inductive Procespartij where
  | openbaarMinisterie | verdachte
  deriving DecidableEq, Repr

/-- Art. 30 lid 1: beroep staat open tegen "rechterlijke bevelen en beschikkingen". Tegen het bevel van de
officier zelf niet; de verdachte vraagt dan eerst het gerecht om wijziging of opheffing (art. 28 lid 3). -/
@[artikel "30" 1]
def art30_lid1_beroepOpen : Bevelgever → Bool
  | .gerecht => true
  | .officierVanJustitie => false

/-- Art. 30 lid 1 en 30a lid 1: de laatste dag voor beroep bij het hof en voor cassatie: veertien dagen, voor
de verdachte na de betekening. Voor het openbaar ministerie noemt de wet geen begin; lezing hier: de dag van
de beschikking. -/
@[artikel "30" 1, artikel "30a" 1]
def art30_laatsteDag (beschikking : Dag) (betekening : Option Dag) : Procespartij → Option Dag
  | .openbaarMinisterie => AlgemeneTermijnenwet.einddag beschikking (.dagen 14)
  | .verdachte => betekening.bind fun d => AlgemeneTermijnenwet.einddag d (.dagen 14)

/-- Art. 30 lid 2: het hof hoort de verdachte of roept hem behoorlijk op, en beslist zo spoedig mogelijk. -/
@[artikel "30" 2]
def art30_lid2_horenInOrde (gehoord behoorlijkOpgeroepen : Bool) : Bool := gehoord || behoorlijkOpgeroepen

/-- Art. 30a lid 2: de laatste dag voor de cassatieschriftuur, een maand na het instellen van het beroep. -/
@[artikel "30a" 2]
def art30a_lid2_laatsteDag (ingesteld : Dag) : Option Dag :=
  AlgemeneTermijnenwet.einddag ingesteld (.maanden 1)

/-- Art. 30a lid 2: het beroep van de verdachte is alleen ontvankelijk met een tijdige schriftuur van een
advocaat. Voor het openbaar ministerie geldt deze eis niet. -/
@[artikel "30a" 2]
def art30a_lid2_ontvankelijk (p : Procespartij) (ingesteld : Dag) (schriftuur : Option Dag)
    (doorAdvocaat : Bool) : Bool :=
  p == .openbaarMinisterie || (doorAdvocaat && match schriftuur, art30a_lid2_laatsteDag ingesteld with
    | some s, some l => decide (s ≤ l)
    | _, _ => false)

/-- Art. 31: het bevel werkt meteen; beroep schorst niet. Het wordt onverwijld betekend. -/
@[artikel "31"]
def art31_uitvoerbaar (_beroepIngesteld : Bool) : Bool := true

/-! ## Art. 32 en 32a: tegemoetkoming en verhoor -/

/-- Hoe de zaak is afgelopen. -/
@[artikel "32" 1]
inductive Art32_Afloop where
  | zonderStrafOfMaatregel
  /-- `onevenredigHard`: gelet op de opgelegde straf was de voorlopige maatregel onevenredig hard. -/
  | metStrafOfMaatregel (onevenredigHard : Bool)
  deriving DecidableEq, Repr

/-- Art. 32 lid 1: kan het gerecht een tegemoetkoming toekennen? Alleen op verzoek, en alleen voor werkelijk
geleden schade. Lid 3: na het overlijden gaat zij naar de erfgenamen. -/
@[artikel "32"]
def art32_kanToekennen (verzocht : Bool) (werkelijkeSchade toegekend : Nat) : Art32_Afloop → Bool
  | .zonderStrafOfMaatregel => verzocht && decide (toegekend ≤ werkelijkeSchade)
  | .metStrafOfMaatregel onevenredig => verzocht && onevenredig && decide (toegekend ≤ werkelijkeSchade)

/-- Art. 32 lid 2: de weg naar het geld volgt art. 533 lid 3 en 534–536 Wetboek van Strafvordering. -/
@[artikel "32" 2]
structure Art32_Procedure where
  /-- Het einde van de zaak, en het verzoek. -/
  einde : Dag
  verzoek : Dag
  toegekend : Nat
  /-- Wat hij nog aan boetes uit onherroepelijke beslissingen moet betalen (art. 534). -/
  openstaand : Nat
  /-- Het bevelschrift van de voorzitter (art. 536). -/
  bevelschrift : Bool
  deriving DecidableEq, Repr

/-- Art. 32 lid 2: wat de griffier uitbetaalt. Een verzoek na drie maanden levert niets op; openstaande boetes gaan eraf. -/
@[artikel "32" 2]
def Art32_Procedure.uitbetaald (p : Art32_Procedure) : Nat :=
  if decide (p.verzoek ≤ WetboekVanStrafvordering.art533_verzoekTot p.einde) && WetboekVanStrafvordering.art536_uitbetalen p.bevelschrift then
    WetboekVanStrafvordering.art534_uitTeKeren p.toegekend p.openstaand
  else 0

/-- Art. 32 lid 2: tot wanneer hoger beroep kan (art. 535): de officier veertien dagen, de verdachte een maand. -/
@[artikel "32" 2]
def art32_lid2_beroepTot (beslissing betekening : Dag) (doorOfficier : Bool) : Dag :=
  WetboekVanStrafvordering.art535_beroepTot beslissing betekening doorOfficier

/-- Uitbetaald wordt nooit meer dan is toegekend. -/
theorem Art32_Procedure.uitbetaald_le (p : Art32_Procedure) : p.uitbetaald ≤ p.toegekend := by
  unfold Art32_Procedure.uitbetaald WetboekVanStrafvordering.art534_uitTeKeren
  split
  · exact Nat.sub_le _ _
  · exact Nat.zero_le _

/-- Art. 32a: horen kan ook per videoconferentie, volgens art. 131a Wetboek van Strafvordering. -/
@[artikel "32a"]
def art32a_videoconferentie (v : WetboekVanStrafvordering.Videoconferentie) : Bool := v.geldtAlsHoren

/-! ## Voorbeelden -/

set_option maxRecDepth 8000 in
/-- De officier beveelt op 9 februari 2024 een onthouding. Zij werkt tot en met 8 augustus 2024. Een verlenging
heeft geen effect: die kan alleen het gerecht geven. -/
example :
    let b : Bevel := { door := .officierVanJustitie, gegevenOp := Datum.nr ⟨2024, 2, 9⟩, verlenging := some 6 }
    b.vanKracht (Datum.nr ⟨2024, 8, 8⟩) = true ∧ b.vanKracht (Datum.nr ⟨2024, 8, 9⟩) = false := by decide

set_option maxRecDepth 8000 in
/-- Betekend op vrijdag 26 april 2024: de veertiende dag is 10 mei, gelijkgesteld met een feestdag. Beroep kan
tot en met maandag 13 mei. -/
example : art30_laatsteDag (Datum.nr ⟨2024, 4, 25⟩) (some (Datum.nr ⟨2024, 4, 26⟩)) .verdachte =
    some (Datum.nr ⟨2024, 5, 13⟩) := by decide

end Wetgeving.WetEconomischeDelicten
