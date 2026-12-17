import ApvNissewaard.H2.Lokaal

/-!
# Hoofdstuk 2, afdeling 2 — Bruikbaarheid, uiterlijk aanzien en veilig gebruik van de
# openbare plaats (2:10–2:23)

Brontekst: `bron/tekst/H2.md`. Geformaliseerd: 2:10, 2:11, 2:12, 2:14, 2:15, 2:16, 2:17, 2:19,
2:21, 2:23. De artikelen 2:10a, 2:10b, 2:18, 2:19a, 2:20 en 2:22 hebben alleen de tekst
"(vervallen)" (zie BEVINDINGEN_H2.md); 2:13 is vervallen.
-/

namespace Apv.H2

open Apv

/-! ## APV 2:10 Voorwerpen op of aan een openbare plaats -/

/-- Waarvoor een openbare plaats (anders dan volgens de publieke functie) gebruikt wordt.
De categorieën komen uit lid 3 en lid 4. -/
inductive Art2_10_Gebruik where
  /-- Lid 3 a: een evenement als bedoeld in 2:24. -/
  | evenement
  /-- Lid 3 b: een standplaats als bedoeld in 5:17. -/
  | standplaats
  /-- Lid 3 c: voorwerpen of stoffen waarop gedachten of gevoelens worden geopenbaard. -/
  | meningsuiting
  /-- Lid 4 a: een terras "als bedoeld in artikel 2:27, tweede lid" (de definitie staat in
  2:27 lid 1 onder b; zie BEVINDINGEN_H2.md). -/
  | terras
  /-- Lid 4 b. -/
  | uitstalling
  /-- Lid 4 c (meldingsplicht). -/
  | bouwobject
  /-- Lid 4 d (meldingsplicht). -/
  | container
  /-- Lid 4 e. -/
  | reclamebord
  /-- Lid 4 f. -/
  | plantenbakOfBank
  /-- Lid 4 g: door het college aangewezen voorwerpen. -/
  | aangewezenVoorwerp
  /-- Al het andere. -/
  | overig
  deriving DecidableEq, Repr

/-- De feiten die 2:10 gebruikt. -/
structure Art2_10_Situatie where
  gebruik : Art2_10_Gebruik
  openbarePlaats : Bool := true
  /-- Lid 1: het gebruik is anders dan overeenkomstig de publieke functie. -/
  andersDanPubliekeFunctie : Bool := true
  vergunning : Bool := false
  /-- Lid 4 aanhef: er wordt voldaan aan de nadere regels van lid 5. -/
  voldoetNadereRegels : Bool := true
  /-- Lid 4 c/d: aantal werkdagen dat de melding vooraf is gedaan (`none`: geen melding). -/
  meldingWerkdagenVooraf : Option Nat := none
  /-- Lid 6: beperkingengebiedactiviteit met eigen regels (Omgevingswet e.d.). -/
  beperkingengebied : Bool := false
  deriving DecidableEq, Repr

/-- APV 2:10 lid 3: uitgezonderd zonder verdere voorwaarden. -/
def art2_10_lid3_uitgezonderd (g : Art2_10_Gebruik) : Bool :=
  match g with
  | .evenement | .standplaats | .meningsuiting => true
  | _ => false

/-- APV 2:10 lid 4 c/d: melding "uiterlijk vijf werkdagen van tevoren". -/
def art2_10_lid4_meldingTijdig : Option Nat → Bool
  | some n => 5 ≤ n
  | none => false

/-- APV 2:10 lid 4: uitgezonderd mits aan de nadere regels wordt voldaan, en voor
bouwobjecten en containers mits tijdig gemeld. -/
def art2_10_lid4_uitgezonderd (s : Art2_10_Situatie) : Bool :=
  s.voldoetNadereRegels &&
  match s.gebruik with
  | .terras | .uitstalling | .reclamebord | .plantenbakOfBank | .aangewezenVoorwerp => true
  | .bouwobject | .container => art2_10_lid4_meldingTijdig s.meldingWerkdagenVooraf
  | _ => false

/-- APV 2:10 lid 1 met de uitzonderingen van lid 3, 4 en 6: overtreding. -/
def art2_10_verboden (s : Art2_10_Situatie) : Prop :=
  overtreding (s.openbarePlaats ∧ s.andersDanPubliekeFunctie)
    (s.vergunning ∨ art2_10_lid3_uitgezonderd s.gebruik ∨ art2_10_lid4_uitgezonderd s ∨
      s.beperkingengebied)

instance : DecidablePred art2_10_verboden := fun s => by
  unfold art2_10_verboden; infer_instance

/-- APV 2:10 lid 7: het bevoegde bestuursorgaan. De burgemeester voor publiek openstaande
gebouwen en erven (art. 174 Gemeentewet), anders het college. -/
def art2_10_lid7_bevoegd (publiekGebouw174 : Bool) : Bestuursorgaan :=
  if publiekGebouw174 then .burgemeester else .college

/-- APV 2:10 lid 2: weigeringsgronden (facultatief: "kan worden geweigerd"). -/
inductive Art2_10_Weigeringsgrond where
  /-- a: schade, gevaar voor bruikbaarheid of veilig gebruik, belemmering van beheer. -/
  | schadeOfGevaar
  /-- b: strijd met redelijke eisen van welstand. -/
  | welstand
  /-- c: overlast voor gebruikers van nabijgelegen onroerende zaken. -/
  | overlast
  deriving DecidableEq, Repr

/-- APV 2:10 lid 2: aanwezigheid van een facultatieve weigeringsgrond. -/
def art2_10_lid2_kanWeigeren (schadeOfGevaar welstand overlast : Prop) : Prop :=
  schadeOfGevaar ∨ welstand ∨ overlast

/-- APV 2:10 lid 5: het college stelt voor de categorieën van lid 4 nadere regels. -/
def art2_10_lid5_nageleefd (regelsVoorCategorieenLid4Vastgesteld : Prop) : Prop :=
  regelsVoorCategorieenLid4Vastgesteld

/-- APV 2:10 lid 8: voor de hier bedoelde gewone vergunning volgt geen fictieve beschikking. -/
def art2_10_lid8_sluitLexSilentioUit (omgevingsvergunning : Bool) : Bool :=
  !omgevingsvergunning

/-- Een container die vier werkdagen van tevoren gemeld is, valt niet onder lid 4 d: zonder
vergunning is dat een overtreding. Bij vijf werkdagen niet. -/
example : art2_10_verboden { gebruik := .container, meldingWerkdagenVooraf := some 4 } := by
  decide
example : ¬ art2_10_verboden { gebruik := .container, meldingWerkdagenVooraf := some 5 } := by
  decide

/-- Lid 3 werkt zonder voorwaarden: een evenement is uitgezonderd, ook als er niet aan de
nadere regels wordt voldaan. Voor een terras (lid 4) is dat anders. -/
theorem art2_10_lid3_onvoorwaardelijk_lid4_niet :
    ¬ art2_10_verboden { gebruik := .evenement, voldoetNadereRegels := false } ∧
    art2_10_verboden { gebruik := .terras, voldoetNadereRegels := false } := by
  decide

/-- Gebruik overeenkomstig de publieke functie is nooit een overtreding van 2:10. -/
theorem art2_10_publieke_functie_vrij (s : Art2_10_Situatie)
    (h : s.andersDanPubliekeFunctie = false) : ¬ art2_10_verboden s := by
  simp [art2_10_verboden, overtreding, h]

/-! ## APV 2:11 (Omgevings-)vergunning voor het aanleggen, beschadigen en veranderen van
een weg -/

/-- APV 2:11: wegwerkzaamheden zonder (of in afwijking van) vergunning. Lid 2: werk in
opdracht van een bestuursorgaan of openbaar lichaam; lid 3: beperkingengebied of
voorziening in hogere regelgeving. -/
def art2_11_verboden (wegwerk vergunningGevolgd inOpdrachtOverheid hogereRegeling : Bool) : Prop :=
  overtreding wegwerk (vergunningGevolgd ∨ inOpdrachtOverheid ∨ hogereRegeling)

/-! ## APV 2:12 Maken, veranderen van een uitweg -/

/-- APV 2:12 lid 2: de verplichte weigeringsgronden ("In afwijking van het bepaalde in
artikel 1:8 wordt de vergunning geweigerd"). -/
structure Art2_12_Feiten where
  /-- a: gevaar voor het verkeer op de weg. -/
  verkeersgevaar : Bool
  /-- b: zonder noodzaak ten koste van een openbare parkeerplaats. -/
  parkeerplaatsZonderNoodzaak : Bool
  /-- c: onaanvaardbare aantasting van openbaar groen. -/
  groenAangetast : Bool
  /-- d: het perceel heeft al een uitweg, … -/
  alOntsloten : Bool
  /-- … en de tweede uitweg gaat ten koste van parkeerplaats of openbaar groen. -/
  tenKosteVanParkerenOfGroen : Bool
  deriving DecidableEq, Repr

/-- APV 2:12 lid 2: de vergunning **moet** geweigerd worden. -/
def art2_12_lid2_moetWeigeren (f : Art2_12_Feiten) : Bool :=
  f.verkeersgevaar || f.parkeerplaatsZonderNoodzaak || f.groenAangetast ||
  (f.alOntsloten && f.tenKosteVanParkerenOfGroen)

/-- Onderdeel d is niet overbodig: een tweede uitweg die (met noodzaak) een parkeerplaats
kost, valt niet onder b maar wel onder d. -/
theorem art2_12_lid2_d_niet_overbodig :
    ∃ f : Art2_12_Feiten, art2_12_lid2_moetWeigeren f = true ∧
      f.verkeersgevaar = false ∧ f.parkeerplaatsZonderNoodzaak = false ∧
      f.groenAangetast = false :=
  ⟨⟨false, false, false, true, true⟩, rfl, rfl, rfl, rfl⟩

/-- APV 2:12 lid 1 en 3: uitweg maken of veranderen zonder vergunning. -/
def art2_12_verboden (uitwegWerk vergunningGevolgd beperkingengebied : Bool) : Prop :=
  overtreding uitwegWerk (vergunningGevolgd ∨ beperkingengebied)

/-! ## APV 2:14 Winkelwagentjes -/

/-- APV 2:14 lid 1 (met lid 3): de plichten van een winkelier die winkelwagentjes ter
beschikking stelt. Onder b vervalt als de Omgevingswet erin voorziet. -/
def art2_14_lid1_nageleefd (herkenningsteken terstondVerwijderd omgevingswetVoorziet : Bool) :
    Bool :=
  herkenningsteken && (terstondVerwijderd || omgevingswetVoorziet)

/-- APV 2:14 lid 2: winkelwagentje na gebruik onbeheerd achterlaten op een openbare plaats. -/
def art2_14_lid2_verboden (p : Plaats) (onbeheerdAchtergelaten : Bool) : Prop :=
  p.openbaar ∧ onbeheerdAchtergelaten

/-- Lid 3 ontheft niet van onderdeel a: zonder herkenningsteken is lid 1 altijd geschonden. -/
theorem art2_14_lid3_alleen_b (b o : Bool) : art2_14_lid1_nageleefd false b o = false := by
  simp [art2_14_lid1_nageleefd]

/-! ## APV 2:15, 2:16, 2:17 -/

/-- APV 2:15: beplanting of voorwerp dat het uitzicht van het wegverkeer belemmert of
anderszins hinder of gevaar oplevert. Of dat zo is, is een open norm. -/
def art2_15_verboden (uitzichtBelemmerd hinderOfGevaar : Prop) : Prop :=
  uitzichtBelemmerd ∨ hinderOfGevaar

/-- De afsluitingen van 2:16. -/
inductive Art2_16_Afsluiting where
  | straatkolk | rioolput | brandkraan | andereNutsafsluiting
  deriving DecidableEq, Repr

/-- De handelingen van 2:16. -/
inductive Art2_16_Handeling where
  | openen | onzichtbaarMaken | afdekken
  deriving DecidableEq, Repr

/-- APV 2:16: een onbevoegde opent, verbergt of dekt een afsluiting af. -/
def art2_16_verboden (_a : Art2_16_Afsluiting) (_h : Art2_16_Handeling) (bevoegd : Bool) :
    Prop :=
  bevoegd = false

/-- APV 2:17: een kelderingang (lager dan de weg) levert gevaar op, en art. 427 onder 1° of
3° Sr voorziet er niet in (lid 2). -/
def art2_17_overtreding (lagerDanWeg gevaar sr427 : Bool) : Prop :=
  overtreding (lagerDanWeg ∧ gevaar) sr427

/-! ## APV 2:19 Gevaarlijk of hinderlijk voorwerp

Maten in centimeters: "lager dan 2,2 meter" is `< 220`, "op grotere afstand dan 0,25 meter"
is `> 25`. Beide grenzen zijn strikt.
-/

/-- Feiten bij 2:19. -/
structure Art2_19_Situatie where
  /-- Prikkeldraad, schrikdraad, puntdraad of ander scherp voorwerp. -/
  scherp : Bool := true
  /-- Op, aan of boven het voetgangers- of (brom)fietsgedeelte van de weg. -/
  bijVoetOfFietsdeel : Bool := true
  /-- Hoogte boven dat weggedeelte, in cm. -/
  hoogte : Cm
  /-- Lid 2: aangebracht op van de weg af gerichte delen van een afscheiding. -/
  afgewendDeel : Bool := false
  /-- Lid 2: afstand tot de uiterste boord van de weg, in cm. -/
  afstandBoord : Cm := 0
  /-- Lid 3: art. 5 WVW 1994 voorziet erin. -/
  wvw : Bool := false
  deriving DecidableEq, Repr

/-- APV 2:19 lid 1. -/
def art2_19_lid1_verbod (s : Art2_19_Situatie) : Prop :=
  s.scherp ∧ s.bijVoetOfFietsdeel ∧ s.hoogte < 220

/-- APV 2:19 lid 2. -/
def art2_19_lid2_uitzondering (s : Art2_19_Situatie) : Prop :=
  s.afgewendDeel ∧ 25 < s.afstandBoord

/-- APV 2:19 lid 1–3: overtreding. -/
def art2_19_verboden (s : Art2_19_Situatie) : Prop :=
  overtreding (art2_19_lid1_verbod s) (art2_19_lid2_uitzondering s ∨ s.wvw)

instance : DecidablePred art2_19_verboden := fun s => by
  unfold art2_19_verboden art2_19_lid1_verbod art2_19_lid2_uitzondering; infer_instance

/-- De grenzen: op precies 2,20 m mag het; op precies 0,25 m van de boord niet. -/
example : ¬ art2_19_verboden { hoogte := 220 } := by decide
example : art2_19_verboden { hoogte := 219 } := by decide
example : art2_19_verboden { hoogte := 100, afgewendDeel := true, afstandBoord := 25 } := by decide
example : ¬ art2_19_verboden { hoogte := 100, afgewendDeel := true, afstandBoord := 26 } := by
  decide

/-- Vanaf 2,2 meter hoogte is er nooit een overtreding, wat de rest ook is. -/
theorem art2_19_hoog_genoeg (s : Art2_19_Situatie) (h : 220 ≤ s.hoogte) :
    ¬ art2_19_verboden s := by
  intro ⟨⟨_, _, hl⟩, _⟩; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hl h)

/-! ## APV 2:21 Voorzieningen voor verkeer en verlichting -/

/-- APV 2:21: de rechthebbende op een bouwwerk moet aanbrengen e.d. van verkeers- en
verlichtingsvoorzieningen gedogen, tenzij hoofdstuk 10 Omgevingswet erin voorziet (lid 2). -/
def art2_21_gedoogplicht (rechthebbende voorzieningVerkeerOfVerlichting owHfst10 : Bool) : Bool :=
  rechthebbende && voorzieningVerkeerOfVerlichting && !owHfst10

/-! ## APV 2:23 Veiligheid op het ijs -/

/-- De gedragingen van 2:23 lid 1. -/
inductive Art2_23_Gedraging where
  /-- a: ijsvlakte beschadigen, verontreinigen, versperren of verkeer belemmeren. -/
  | ijsvlakte
  /-- b: veiligheidsbakens verplaatsen, wegnemen, beschadigen of gebruik verijdelen. -/
  | baken
  deriving DecidableEq, Repr

/-- APV 2:23: verboden gedrag op een voor het publiek toegankelijke ijsvlakte, tenzij hogere
regelgeving erin voorziet (lid 2). -/
def art2_23_verboden (_g : Art2_23_Gedraging) (publiekToegankelijkIjs hogereRegeling : Bool) :
    Prop :=
  overtreding publiekToegankelijkIjs hogereRegeling

end Apv.H2
