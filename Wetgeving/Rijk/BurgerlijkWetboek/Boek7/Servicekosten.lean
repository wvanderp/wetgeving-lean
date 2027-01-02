import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Huurprijs

/-!
# Burgerlijk Wetboek Boek 7, titel 4, afdeling 5: servicekosten, waarborgsom en de uitspraak van de huurcommissie (art. 7:258–7:265)

Bron: BWBR0005290, toestand 1 januari 2027.
<https://wetten.overheid.nl/BWBR0005290/2027-01-01>

De termijnen voor de huurcommissie staan in `Huurcommissieverzoek` (`Huurprijs.lean`), en welke bepaling voor welke huur geldt in `Huurprijsbepaling.geldt`. Bedragen in centen.

Art. 7:258 lid 1 en 2, 7:259 lid 1 en 2, 7:260 lid 1 en 7:261 lid 1 gelden in hun tekst van 2027 alleen voor huurcontracten vanaf 1 januari 2027 (art. 208ga Overgangswet, Stb. 2025, 156). De oude regels staan in `Servicekosten2026.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Een all-inprijs splitsen (art. 7:258) -/

/-- Een voorstel van de huurder om een all-inprijs te splitsen (art. 7:258). -/
@[artikel "7:258" 1, artikel "7:258" 2]
structure Splitsingsvoorstel where
  /-- Lid 1: de overeenkomst omvat meer dan het gebruik en noemt alleen de prijs, niet de huurprijs. -/
  allIn : Bool := true
  gedaan : Dag
  ingang : Dag
  schriftelijk : Bool := true
  /-- Lid 2 onder a: de geldende prijs. -/
  geldendePrijs : Bool := true
  /-- Onder b, c en d: de nieuwe huurprijs, het voorschot van de servicekosten en de ingangsdag. -/
  nieuweHuurprijs : Bool := true
  voorschot : Bool := true
  ingangsdag : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:258 lid 4: heeft het voorstel een gebrek waardoor de oude prijs blijft gelden? Dat de geldende prijs ontbreekt (onder a) telt niet, net als bij art. 7:252 lid 4. -/
@[artikel "7:258" 1, artikel "7:258" 2, artikel "7:258" 4]
def Splitsingsvoorstel.gebrekkig (s : Splitsingsvoorstel) : Bool :=
  !s.allIn || !s.schriftelijk || decide (s.ingang < maandenLater s.gedaan 2) || !s.nieuweHuurprijs || !s.voorschot || !s.ingangsdag

/-- Art. 7:258 lid 2: voldoet het voorstel aan alle eisen? -/
@[artikel "7:258" 1, artikel "7:258" 2]
def Splitsingsvoorstel.volledig (s : Splitsingsvoorstel) : Bool := !s.gebrekkig && s.geldendePrijs

/-- Art. 7:258 lid 4: wat de huurder na instemming betaalt. -/
@[artikel "7:258" 4]
def Splitsingsvoorstel.prijsNaInstemming (s : Splitsingsvoorstel) (oud nieuw : Nat) (verhuurderNietBenadeeld : Bool) : Nat := if s.gebrekkig && !verhuurderNietBenadeeld then oud else nieuw

/-- **Wie € 700 all-in betaalt, kan vragen om de prijs te splitsen**, twee maanden van tevoren en op papier. Noemt het contract al een kale huur, dan kan het niet. -/
theorem art7_258_allIn (o n : Nat) : let s : Splitsingsvoorstel := { gedaan := Datum.nr ⟨2026, 3, 1⟩, ingang := Datum.nr ⟨2026, 5, 1⟩ }
    s.volledig = true ∧ Splitsingsvoorstel.gebrekkig { s with gedaan := Datum.nr ⟨2026, 3, 2⟩ } = true ∧ Splitsingsvoorstel.gebrekkig { s with allIn := false } = true ∧ Splitsingsvoorstel.gebrekkig { s with schriftelijk := false } = true ∧
    Splitsingsvoorstel.volledig { s with geldendePrijs := false } = false ∧ Splitsingsvoorstel.gebrekkig { s with geldendePrijs := false } = false ∧ Splitsingsvoorstel.gebrekkig { s with voorschot := false } = true ∧ Splitsingsvoorstel.gebrekkig { s with nieuweHuurprijs := false } = true ∧
    Splitsingsvoorstel.gebrekkig { s with ingangsdag := false } = true ∧ Splitsingsvoorstel.prijsNaInstemming { s with allIn := false } o n false = o ∧ Splitsingsvoorstel.prijsNaInstemming { s with allIn := false } o n true = n := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩ <;>
    simp [Splitsingsvoorstel.prijsNaInstemming, Splitsingsvoorstel.gebrekkig]

/-- Art. 7:258 lid 3: wat de huurcommissie vaststelt als de verhuurder niet instemt: de huurprijs, en het voorschot voor zover dat nodig is. `none`: het verzoek kan niet, omdat het geen all-inprijs is, de verhuurder al instemde of de zes weken om zijn. -/
@[artikel "7:258" 3]
def Splitsingsvoorstel.naHuurcommissie (s : Splitsingsvoorstel) (ingestemd : Bool) (verzocht : Dag) (huurprijs voorschot : Nat) (voorschotNodig : Bool) : Option (Nat × Option Nat) :=
  if s.allIn && !ingestemd && Huurcommissieverzoek.allInPrijs.opTijd s.ingang verzocht then some (huurprijs, if voorschotNodig then some voorschot else none) else none

/-- **Weigert de verhuurder te splitsen, dan doet de huurcommissie het**, als de huurder binnen zes weken na de voorgestelde dag komt. Voorgesteld per 1 mei 2026: tot en met 12 juni. -/
theorem art7_258_lid3_commissie (d : Dag) (h v : Nat) : let s : Splitsingsvoorstel := { gedaan := Datum.nr ⟨2026, 3, 1⟩, ingang := Datum.nr ⟨2026, 5, 1⟩ }; let juni := Datum.nr ⟨2026, 6, 12⟩
    s.naHuurcommissie false juni h v true = some (h, some v) ∧ s.naHuurcommissie false juni h v false = some (h, none) ∧ s.naHuurcommissie false (juni + 1) h v true = none ∧ s.naHuurcommissie true d h v true = none ∧ Splitsingsvoorstel.naHuurcommissie { s with allIn := false } false d h v true = none := by
  have h1 : Huurcommissieverzoek.allInPrijs.opTijd (Datum.nr ⟨2026, 5, 1⟩) (Datum.nr ⟨2026, 6, 12⟩) = true := by decide +kernel
  have h2 : Huurcommissieverzoek.allInPrijs.opTijd (Datum.nr ⟨2026, 5, 1⟩) (Datum.nr ⟨2026, 6, 12⟩ + 1) = false := by decide +kernel
  simp [Splitsingsvoorstel.naHuurcommissie, h1, h2]

/-! ## Wat de huurder voor energie en diensten betaalt (art. 7:259 en 7:260) -/

/-- Art. 7:259 lid 1: wat de huurder aan servicekosten moet betalen: het bedrag volgens de wettelijke voorschriften voor de berekening (`volgensVoorschrift`, als die er zijn), of anders een redelijke vergoeding, en nooit meer dan het maximum uit de ministeriële regeling (art. 7:237 lid 3; nog niet in Lean). Wat huurder
en verhuurder afspraken, noemt het lid sinds 2027 niet meer. -/
@[artikel "7:259" 1, artikel "7:237" 3]
def art7_259_verschuldigd (volgensVoorschrift : Option Nat) (redelijk : Nat) (maximum : Option Nat) : Nat := let bedrag := volgensVoorschrift.getD redelijk; maximum.elim bedrag (min bedrag)

/-- **Het voorschrift gaat voor op wat redelijk is, en het maximum van de minister op allebei.** -/
theorem art7_259_lid1_bedrag (v r m : Nat) : art7_259_verschuldigd none r none = r ∧ art7_259_verschuldigd (some v) r none = v ∧ art7_259_verschuldigd (some v) r (some m) ≤ m ∧ art7_259_verschuldigd none r (some m) ≤ r ∧ art7_259_verschuldigd none 9000 (some 8000) = 8000 := by
  refine ⟨rfl, rfl, Nat.min_le_right .., Nat.min_le_left .., by decide⟩

/-- Art. 7:259 lid 2: de laatste dag voor het jaaroverzicht over kalenderjaar `jaar`, zes maanden na afloop. -/
@[artikel "7:259" 2]
def overzichtUiterlijk (jaar : Nat) : Dag := huurtermijnEinde (Datum.nr ⟨jaar, 12, 31⟩) (.maanden 6)

/-- Art. 7:259 lid 2 en 7:261a lid 2: moet de verhuurder over deze kosten elk jaar een overzicht geven? Niet over de huurprijs. Voor de energieprestatievergoeding is de regel van overeenkomstige toepassing, waar art. 7:261a geldt. -/
@[artikel "7:259" 2, artikel "7:261a" 2]
def Huurkosten.inJaaroverzicht (k : Huurkosten) (r : Huurprijsregime) : Bool := match k with
  | .huurprijs => false
  | .nutsvoorzieningen | .servicekosten => Huurprijsbepaling.servicekosten.geldt r
  | .energieprestatievergoeding => Huurprijsbepaling.energieprestatie.geldt r

/-- Een jaaroverzicht van de kosten (art. 7:259 lid 2). -/
@[artikel "7:259" 2]
structure Kostenoverzicht where
  /-- De dag waarop de huurder het kreeg. -/
  verstrekt : Option Dag
  /-- De kosten staan er naar soort uitgesplitst in, dus niet alleen als één totaal. -/
  naarSoort : Bool := true
  /-- Er staat in hoe zij zijn berekend. -/
  berekening : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:259 lid 2: kwam de verhuurder zijn plicht over kalenderjaar `jaar` op tijd en volledig na? -/
@[artikel "7:259" 2, artikel "7:261a" 2]
def Kostenoverzicht.volledigOpTijd (o : Kostenoverzicht) (jaar : Nat) : Bool := o.verstrekt.any (· ≤ overzichtUiterlijk jaar) && o.naarSoort && o.berekening

/-- **"Servicekosten 2025: € 1.200" zonder uitleg is geen afrekening**, en een nette afrekening op 1 juli 2026 is een dag te laat. Ook over de energieprestatievergoeding moet er een jaaroverzicht komen (art. 7:261a lid 2), maar in de vrije sector geldt dat artikel niet. -/
theorem art7_259_lid2_totaal : let o : Kostenoverzicht := { verstrekt := some (Datum.nr ⟨2026, 6, 30⟩) }
    o.volledigOpTijd 2025 = true ∧ Kostenoverzicht.volledigOpTijd { o with verstrekt := some (Datum.nr ⟨2026, 7, 1⟩) } 2025 = false ∧ Kostenoverzicht.volledigOpTijd { o with verstrekt := none } 2025 = false ∧ Kostenoverzicht.volledigOpTijd { o with naarSoort := false } 2025 = false ∧
    Kostenoverzicht.volledigOpTijd { o with berekening := false } 2025 = false ∧ Huurkosten.energieprestatievergoeding.inJaaroverzicht .gereguleerd = true ∧ Huurkosten.energieprestatievergoeding.inJaaroverzicht .vrij = false ∧ Huurkosten.servicekosten.inJaaroverzicht .vrij = true ∧
    Huurkosten.nutsvoorzieningen.inJaaroverzicht .ligplaats = true ∧ Huurkosten.huurprijs.inJaaroverzicht .gereguleerd = false := by decide +kernel

/-- Kosten die de verhuurder zelf in rekening kreeg (art. 7:259 lid 2). -/
@[artikel "7:259" 2]
inductive Kostenperiode where
  | kalenderjaar (jaar : Nat)
  /-- Een andere periode van twaalf maanden die een boekjaar is en op deze dag eindigt. -/
  | boekjaar (einde : Datum)
  deriving DecidableEq, Repr

/-- Art. 7:259 lid 2: in welk jaaroverzicht horen de kosten? Een boekjaar in het jaar waarin het eindigt. -/
@[artikel "7:259" 2]
def Kostenperiode.overzicht : Kostenperiode → Nat
  | .kalenderjaar j => j
  | .boekjaar e => e.jaar

/-- Art. 7:259 lid 3: de dagen van jaar `jaar` waarover het overzicht gaat: het hele jaar, of tot en met de laatste huurdag als de huur dat jaar eindigt. -/
@[artikel "7:259" 3]
def overzichtTijdvak (jaar : Nat) (einde : Option Dag) : Dag × Dag := let laatste := Datum.nr ⟨jaar, 12, 31⟩; (Datum.nr ⟨jaar, 1, 1⟩, einde.elim laatste (min laatste))

/-- Art. 7:259 lid 4: moet de verhuurder de huurder de facturen laten zien? Als die erom vraagt en het overzicht er is. -/
@[artikel "7:259" 4]
def art7_259_inzage (overzichtVerstrekt gevraagd : Bool) : Bool := overzichtVerstrekt && gevraagd

/-- **De afrekening over 2025 moet er uiterlijk op 30 juni 2026 zijn, en tot en met 30 juni 2028 kun je haar aanvechten**, ook als zij nooit kwam. Stookkosten van juli 2024 tot en met juni 2025 horen bij 2025. Wie op 15 mei vertrekt, krijgt een afrekening tot die dag. -/
theorem art7_259_afrekening : overzichtUiterlijk 2025 = Datum.nr ⟨2026, 6, 30⟩ ∧ Huurcommissieverzoek.servicekosten.uiterlijk (overzichtUiterlijk 2025) = some (Datum.nr ⟨2028, 6, 30⟩) ∧ (Kostenperiode.boekjaar ⟨2025, 6, 30⟩).overzicht = (Kostenperiode.kalenderjaar 2025).overzicht ∧
    overzichtTijdvak 2026 (some (Datum.nr ⟨2026, 5, 15⟩)) = (Datum.nr ⟨2026, 1, 1⟩, Datum.nr ⟨2026, 5, 15⟩) ∧ overzichtTijdvak 2026 none = (Datum.nr ⟨2026, 1, 1⟩, Datum.nr ⟨2026, 12, 31⟩) ∧ overzichtTijdvak 2026 (some (Datum.nr ⟨2027, 2, 1⟩)) = overzichtTijdvak 2026 none ∧
    art7_259_inzage true true = true ∧ art7_259_inzage false true = false ∧ art7_259_inzage true false = false := by decide +kernel

/-- Een verzoek over servicekosten (art. 7:260). -/
@[artikel "7:260" 1, artikel "7:260" 2, artikel "7:260" 3]
structure Servicekostenverzoek where
  /-- De kostensoorten, zoals gas of meubels, elk met de tijdvakken in maanden waarover het verzoek gaat. -/
  tijdvakken : List (Huurpost × List Nat)
  doorVerhuurder : Bool := false
  /-- Lid 3: de verhuurder vulde het formulier in, sinds 2027 dat van de huurcommissie en niet meer dat van de minister. -/
  formulier : Bool := false
  /-- Huurder en verhuurder zijn het al eens. -/
  eens : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:260: kan de huurcommissie dit verzoek behandelen? Het gaat alleen over servicekosten (`isServicekosten`: de indeling van art. 7:237, voor oudere contracten `Huurpost.valtOnderGeschil2026`), en per kostensoort over hoogstens één tijdvak van hoogstens twaalf maanden, ook als dezelfde soort twee keer
in de lijst staat. Leeskeuze: het formulier van lid 3 is alleen nodig bij een verzoek van de verhuurder. -/
@[artikel "7:260" 1, artikel "7:260" 2, artikel "7:260" 3]
def Servicekostenverzoek.ontvankelijk (s : Servicekostenverzoek) (isServicekosten : Huurpost → Bool := (·.soort == some .servicekosten)) : Bool :=
  !s.eens && s.tijdvakken.all (fun t => isServicekosten t.1 && decide (((s.tijdvakken.filter (·.1 == t.1)).flatMap (·.2)).length ≤ 1) && t.2.all (· ≤ 12)) && (!s.doorVerhuurder || s.formulier)

/-- **Drie jaar servicekosten in één keer laten toetsen kan niet**: per jaar een verzoek. Gas en meubels over hetzelfde jaar kunnen wel samen. Over een dienst die geen servicekosten is, gaat de huurcommissie hier niet. -/
theorem art7_260_drieJaar : let meubels := Huurpost.dienst .roerendeZaken; let gas := Huurpost.nutsvoorziening true
    Servicekostenverzoek.ontvankelijk { tijdvakken := [(meubels, [12, 12, 12])] } = false ∧ Servicekostenverzoek.ontvankelijk { tijdvakken := [(meubels, [12]), (gas, [12])] } = true ∧
    Servicekostenverzoek.ontvankelijk { tijdvakken := [(meubels, [13])] } = false ∧ Servicekostenverzoek.ontvankelijk { tijdvakken := [(meubels, [12])], doorVerhuurder := true } = false ∧
    Servicekostenverzoek.ontvankelijk { tijdvakken := [(meubels, [12])], doorVerhuurder := true, formulier := true } = true ∧ Servicekostenverzoek.ontvankelijk { tijdvakken := [(meubels, [12])], eens := true } = false ∧
    Servicekostenverzoek.ontvankelijk { tijdvakken := [(.dienst .andere, [12])] } = false ∧ Servicekostenverzoek.ontvankelijk { tijdvakken := [(.gebruik, [12])] } = false := by decide

/-- Twee halve jaren zijn ook twee tijdvakken, en één soort met een te lang tijdvak bederft het hele verzoek. Wie dezelfde soort op twee regels zet, vraagt nog steeds twee tijdvakken. -/
theorem art7_260_tweeHalven : let meubels := Huurpost.dienst .roerendeZaken; let gas := Huurpost.nutsvoorziening true
    Servicekostenverzoek.ontvankelijk { tijdvakken := [(meubels, [6, 6])] } = false ∧ Servicekostenverzoek.ontvankelijk { tijdvakken := [(gas, [12]), (meubels, [13])] } = false ∧
    Servicekostenverzoek.ontvankelijk { tijdvakken := [(meubels, [12]), (meubels, [12])] } = false ∧ Servicekostenverzoek.ontvankelijk { tijdvakken := [(meubels, [12]), (meubels, [])] } = true := by decide

/-! ## Het voorschot (art. 7:261) -/

/-- Waarom de verhuurder het voorschot voor de servicekosten verhoogt (art. 7:261 lid 1). Tot 2027, en nu nog bij oudere contracten, ging dit alleen over energie met een eigen meter. -/
@[artikel "7:261" 1]
inductive Voorschotgrond where
  /-- Na het ingaan van de huur zo afgesproken, vanaf deze dag. -/
  | afspraak (vanaf : Dag)
  /-- a: de levering is in overleg uitgebreid, tijdens de betalingstermijn die loopt van `begin` tot en met `einde`. `vanafBegin`: meteen vanaf het begin daarvan. -/
  | uitbreiding (begin einde : Dag) (vanafBegin : Bool)
  /-- b: het laatste jaaroverzicht is verstrekt, in de betalingstermijn die op `einde` afloopt. `alGebruikt`: datzelfde overzicht leidde al eens tot een verhoging. -/
  | overzicht (einde : Dag) (alGebruikt : Bool)
  /-- Bijvoorbeeld omdat hij hogere prijzen verwacht. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 7:261 lid 1: vanaf welke dag het hogere voorschot geldt; `none`: het mag niet. -/
@[artikel "7:261" 1]
def Voorschotgrond.vanaf : Voorschotgrond → Option Dag
  | .afspraak d => some d
  | .uitbreiding begin_ einde vanafBegin => some (if vanafBegin then begin_ else einde + 1)
  | .overzicht einde alGebruikt => if alGebruikt then none else some (einde + 1)
  | .anders => none

/-- **"De energie wordt duurder" is geen reden om het voorschot te verhogen; de afrekening van vorig jaar wel, één keer.** -/
theorem art7_261_voorschot (e : Dag) : Voorschotgrond.anders.vanaf = none ∧ (Voorschotgrond.overzicht e false).vanaf = some (e + 1) ∧ (Voorschotgrond.overzicht e true).vanaf = none ∧ (Voorschotgrond.uitbreiding (e - 30) e false).vanaf = some (e + 1) ∧
    (Voorschotgrond.uitbreiding (e - 30) e true).vanaf = some (e - 30) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Een wijziging van wat de verhuurder aan een groep huurders levert (art. 7:261 lid 2). -/
@[artikel "7:261" 2]
structure Leveringswijziging where
  /-- De zaken of diensten kunnen alleen aan een aantal huurders samen worden geleverd, zoals schoonmaak van het trappenhuis. -/
  alleenGezamenlijk : Bool := true
  huurders : Nat
  ingestemd : Nat
  /-- Deze huurder stemde zelf in. -/
  zelfIngestemd : Bool := false
  /-- De dag waarop de verhuurder schriftelijk liet weten dat 70% instemde. -/
  kennisgegeven : Option Dag := none
  /-- De dag waarop de huurder naar de rechter ging, en of die het voorstel redelijk vond. -/
  rechter : Option (Dag × Bool) := none
  deriving DecidableEq, Repr

/-- Art. 7:261 lid 2: is deze huurder aan de wijziging en het nieuwe voorschot gebonden? Bij 70% instemming ook als hij tegen was, tenzij hij binnen acht weken na de kennisgeving naar de rechter ging en die het voorstel onredelijk vond. Leeskeuze: wie al vóór de kennisgeving naar de rechter ging, is ook op tijd, want het oordeel over de redelijkheid is er dan al. Andere lezing, naar de letter: de acht weken beginnen pas "na de schriftelijke kennisgeving", dus een eerdere vordering telt niet. -/
@[artikel "7:261" 2]
def Leveringswijziging.gebonden (l : Leveringswijziging) : Bool :=
  l.zelfIngestemd || (l.alleenGezamenlijk && decide (70 * l.huurders ≤ 100 * l.ingestemd) && !l.rechter.any fun (d, redelijk) => l.kennisgegeven.all (fun k => decide (d ≤ huurtermijnEinde k (.weken 8))) && !redelijk)

/-- **Zeven van de tien buren kunnen je aan een schoonmaker helpen die je niet wilt.** Anders dan bij renovatie (art. 7:220 lid 3) mag het gebouw klein zijn. Voor iets dat ook per woning kan, telt de meerderheid niet. -/
theorem art7_261_schoonmaker : let k := Datum.nr ⟨2026, 3, 12⟩; let l : Leveringswijziging := { huurders := 10, ingestemd := 7, kennisgegeven := some k }
    l.gebonden = true ∧ Leveringswijziging.gebonden { l with ingestemd := 6 } = false ∧ Leveringswijziging.gebonden { l with alleenGezamenlijk := false } = false ∧ Leveringswijziging.gebonden { l with rechter := some (k + 56, false) } = false ∧
    Leveringswijziging.gebonden { l with rechter := some (k + 57, false) } = true ∧ Leveringswijziging.gebonden { l with rechter := some (k + 56, true) } = true ∧ Leveringswijziging.gebonden { l with huurders := 4, ingestemd := 3 } = true ∧
    Renovatievoorstel.gedogen { redelijk := false, eenheden := 4, huurders := 4, ingestemd := 3, kennisgegeven := some k } = false ∧ Leveringswijziging.gebonden { l with ingestemd := 1, zelfIngestemd := true } = true := by decide +kernel

/-- Art. 7:261 lid 3: het voorschot nadat de huurcommissie heeft gekeken: alleen als het aanzienlijk hoger is dan de verwachte kosten, wordt het verlaagd tot een redelijk bedrag. -/
@[artikel "7:261" 3]
def art7_261_verlaagd (voorschot redelijk : Nat) (aanzienlijkHoger : Bool) : Nat := if aanzienlijkHoger then min voorschot redelijk else voorschot

/-- **De huurcommissie kan een voorschot verlagen, nooit verhogen**, en een klein verschil blijft tot de afrekening staan. -/
theorem art7_261_nooitHoger (v r : Nat) (a : Bool) : art7_261_verlaagd v r a ≤ v ∧ art7_261_verlaagd v r false = v ∧ art7_261_verlaagd 20000 12000 true = 12000 := by
  refine ⟨?_, rfl, by decide⟩
  cases a <;> simp [art7_261_verlaagd] <;> omega

/-! ## De waarborgsom (art. 7:261b) -/

/-- Een waarborgsom bij het einde van de huur (art. 7:261b). -/
@[artikel "7:261b" 1, artikel "7:261b" 2, artikel "7:261b" 3, artikel "7:261b" 4]
structure Huurwaarborg where
  /-- Lid 1: afgesproken in de huurovereenkomst. -/
  afgesproken : Bool := true
  bedrag : Nat
  huurprijs : Nat
  /-- De schade waarvoor de huurder kan opdraaien (art. 7:218), met de aangetoonde herstelkosten. -/
  schade : List (Huurschade × Nat) := []
  /-- Wat de huurder nog niet betaalde, naar soort. -/
  open_ : List (Huurkosten × Nat) := []
  deriving DecidableEq, Repr

namespace Huurwaarborg

/-- Art. 7:261b lid 1 en 2: wat de verhuurder als waarborgsom mag vragen: hoogstens twee keer de huurprijs, zonder servicekosten. -/
@[artikel "7:261b" 1, artikel "7:261b" 2]
def toegestaan (w : Huurwaarborg) : Nat := if w.afgesproken then min w.bedrag (2 * w.huurprijs) else 0

/-- Art. 7:261b lid 3: wat de verhuurder mag aftrekken: aangetoonde kosten van schade waarvoor de huurder aansprakelijk is, en open huur, servicekosten en energieprestatievergoeding. Energie hoort bij de servicekosten; alleen bij een contract van vóór 2027 is energie met een eigen meter (`nutsvoorzieningen`) een eigen soort, en die noemt de wet niet. -/
@[artikel "7:261b" 3]
def aftrek (w : Huurwaarborg) : Nat := ((w.schade.filter (·.1.aansprakelijk)).map (·.2)).sum + ((w.open_.filter (·.1 != .nutsvoorzieningen)).map (·.2)).sum

/-- Art. 7:261b lid 3: wat de huurder terugkrijgt. -/
@[artikel "7:261b" 3]
def terug (w : Huurwaarborg) : Nat := w.bedrag - w.aftrek

/-- Art. 7:261b lid 3: de laatste dag voor terugbetaling: veertien dagen na het einde, of dertig als er iets te verrekenen is. -/
@[artikel "7:261b" 3]
def uiterlijk (w : Huurwaarborg) (einde : Dag) : Dag := huurtermijnEinde einde (.dagen (if w.aftrek = 0 then 14 else 30))

/-- Art. 7:261b lid 4: moet de verhuurder schriftelijk een volledige kostenspecificatie geven? -/
@[artikel "7:261b" 4]
def specificatie (w : Huurwaarborg) : Bool := w.aftrek != 0

end Huurwaarborg

/-- **Drie maanden borg mag niet, en de verhuurder houdt niet zomaar geld in.** Huur € 700, borg € 1.400. Voor een kapotte deur van € 200 krijgt de huurder op de dertigste dag € 1.200 en een specificatie; zonder schade alles binnen twee weken. Een ingegooide ruit is niet voor hem. -/
theorem art7_261b_borg : let e := Datum.nr ⟨2026, 3, 31⟩; let w : Huurwaarborg := { bedrag := 140000, huurprijs := 70000 }
    Huurwaarborg.toegestaan { w with bedrag := 210000 } = 140000 ∧ w.toegestaan = 140000 ∧ Huurwaarborg.toegestaan { w with afgesproken := false } = 0 ∧ w.terug = 140000 ∧ w.uiterlijk e = Datum.nr ⟨2026, 4, 14⟩ ∧ w.specificatie = false ∧
    Huurwaarborg.terug { w with schade := [({}, 20000)] } = 120000 ∧ Huurwaarborg.uiterlijk { w with schade := [({}, 20000)] } e = Datum.nr ⟨2026, 4, 30⟩ ∧ Huurwaarborg.specificatie { w with schade := [({}, 20000)] } = true ∧
    Huurwaarborg.terug { w with schade := [({ buitenzijde := true }, 20000)] } = 140000 ∧ Huurwaarborg.terug { w with open_ := [(.huurprijs, 70000), (.servicekosten, 5000)] } = 65000 := by decide +kernel

/-- **Een open energierekening via de tussenmeter mag de verhuurder bij een contract vanaf 2027 van de borg aftrekken, bij een ouder contract niet**: art. 7:261b lid 3 onder b noemt de huurprijs, de servicekosten en de energieprestatievergoeding, en gas via een eigen meter hoort pas sinds 2027 bij de servicekosten. -/
theorem art7_261b_energie (b h n : Nat) : let w (k : Huurkosten) : Huurwaarborg := { bedrag := b, huurprijs := h, open_ := [(k, n)] }
    (Huurpost.nutsvoorziening true).soort = some .servicekosten ∧ (w .servicekosten).terug = b - n ∧ (w .nutsvoorzieningen).terug = b ∧ (w .energieprestatievergoeding).terug = b - n := by simp [Huurwaarborg.terug, Huurwaarborg.aftrek, Huurpost.soort, BesluitServicekosten.Servicepost.aangewezen]

/-! ## Na de uitspraak, en verboden voordelen (art. 7:262–7:265) -/

/-- Art. 7:262 lid 1: zijn huurder en verhuurder aan de uitspraak van de huurcommissie gebonden? Tenzij een van hen binnen acht weken na de verzending de rechter om een beslissing vroeg "over het punt waarover de huurcommissie om een uitspraak was verzocht" (`overDitPunt`). Leeskeuze: een vordering over dat punt van vóór de verzending telt ook, want dan ligt het al bij de rechter. Andere lezing, naar de letter: alleen een vordering "binnen acht weken nadat" het afschrift is verzonden, dus wie eerder vorderde, is toch gebonden. -/
@[artikel "7:262" 1]
def art7_262_gebonden (verzonden : Dag) (gevorderd : Option Dag) (overDitPunt : Bool := true) : Bool := !(overDitPunt && gevorderd.any (· ≤ huurtermijnEinde verzonden (.weken 8)))

/-- **Wie acht weken stilzit, heeft de uitspraak van de huurcommissie "afgesproken".** En wie wel naar de kantonrechter gaat, heeft daarna geen hoger beroep. -/
theorem art7_262_achtWeken : let v := Datum.nr ⟨2026, 3, 12⟩
    art7_262_gebonden v none = true ∧ art7_262_gebonden v (some (v + 56)) = false ∧ art7_262_gebonden v (some (v + 57)) = true ∧ Huurbeslissing.naHuurcommissie.hogereVoorziening = false := by decide +kernel

/-- **Lag het punt al bij de rechter, dan bindt de uitspraak van de huurcommissie niet** (art. 7:262 lid 1, gekozen lezing). Verzonden op 12 maart 2026, gevorderd op 1 maart. Ging die vordering over iets anders, dan bindt de uitspraak wel. -/
theorem art7_262_alBijRechter : let v := Datum.nr ⟨2026, 3, 12⟩
    art7_262_gebonden v (some (Datum.nr ⟨2026, 3, 1⟩)) = false ∧ art7_262_gebonden v (some (v - 1)) = false ∧ art7_262_gebonden v (some (Datum.nr ⟨2026, 3, 1⟩)) false = true := by decide +kernel

/-- **Wie na een uitspraak over de huurprijs over de servicekosten gaat procederen, zit aan die huurprijs vast** (art. 7:262 lid 1): alleen een vordering over hetzelfde punt haalt de uitspraak onderuit. -/
theorem art7_262_anderPunt (v : Dag) (g : Option Dag) : art7_262_gebonden v g false = true := by simp [art7_262_gebonden]

/-- Art. 7:246 met 7:262 lid 1: de geldende huurprijs: wat partijen afspraken, of wat de huurcommissie vaststelde als zij aan die uitspraak zijn gebonden. `gevorderd`: de dag van een vordering over de huurprijs. -/
@[artikel "7:246", artikel "7:262" 1]
def geldendeHuurprijs (afgesproken : Nat) (uitspraak : Option (Nat × Dag)) (gevorderd : Option Dag) : Nat := (uitspraak.filter fun u => art7_262_gebonden u.2 gevorderd).elim afgesproken (·.1)

/-- **Een te hoge huur blijft gelden zolang niemand haar laat toetsen.** Na een uitspraak geldt de lagere prijs, tenzij een van beiden op tijd naar de rechter stapt. -/
theorem art7_246_afgesproken (a u : Nat) (g : Option Dag) : let v := Datum.nr ⟨2026, 3, 12⟩
    geldendeHuurprijs a none g = a ∧ geldendeHuurprijs a (some (u, v)) none = u ∧ geldendeHuurprijs a (some (u, v)) (some (v + 56)) = a := by
  have h : art7_262_gebonden (Datum.nr ⟨2026, 3, 12⟩) (some (Datum.nr ⟨2026, 3, 12⟩ + 56)) = false := by decide +kernel
  refine ⟨rfl, rfl, ?_⟩
  simp only [geldendeHuurprijs, Option.filter, h]; rfl

/-- Art. 7:263: de eerste dag van de nieuwe huurprijs na een uitspraak: de dag uit het voorstel, of zonder voorstel de dag van het verzoek of de vordering; een latere dag in de uitspraak gaat voor. -/
@[artikel "7:263"]
def art7_263_ingang (voorgesteld : Option Dag) (verzocht : Dag) (inUitspraak : Option Dag) : Dag := let gewoon := voorgesteld.getD verzocht; inUitspraak.elim gewoon (max gewoon)

/-- **Procederen vertraagt de huurverhoging niet**: zij werkt terug tot de dag uit het voorstel. De uitspraak kan een latere dag noemen, geen eerdere. -/
theorem art7_263_terug (v z u : Dag) : art7_263_ingang (some v) z none = v ∧ art7_263_ingang none z none = z ∧ v ≤ art7_263_ingang (some v) z (some u) ∧ (v ≤ u → art7_263_ingang (some v) z (some u) = u) := by
  refine ⟨rfl, rfl, Nat.le_max_left .., fun h => Nat.max_eq_right h⟩

/-- Een beding bij het sluiten van de huur dat iemand een voordeel geeft (art. 7:264). -/
@[artikel "7:264" 1, artikel "7:264" 2]
inductive Nevenvoordeel where
  /-- Lid 1: voor de huurder of de verhuurder. -/
  | partij (betreftHuurprijs : Bool)
  /-- Lid 2: door of tegenover een derde, zoals een bemiddelaar of de vorige huurder. -/
  | derde
  deriving DecidableEq, Repr

/-- Art. 7:264: het lot van het beding, voor zover het voordeel niet redelijk is. Over de huurprijs gaan andere regels. -/
@[artikel "7:264" 1, artikel "7:264" 2]
def Nevenvoordeel.geldigheid (n : Nevenvoordeel) (redelijk : Bool) : Geldigheid := if redelijk || n == .partij true then .geldig else .nietig

/-- **Sleutelgeld en bemiddelingskosten voor niets zijn nietig, wie ze ook vraagt.** Een te hoge huurprijs pak je zo niet aan; daarvoor is de huurcommissie. Dit geldt voor elke woonruimte, ook in de vrije sector. -/
theorem art7_264_sleutelgeld (r : Huurprijsregime) (b : Bool) : (Nevenvoordeel.partij false).geldigheid false = .nietig ∧ Nevenvoordeel.derde.geldigheid false = .nietig ∧ (Nevenvoordeel.partij true).geldigheid false = .geldig ∧ (Nevenvoordeel.partij b).geldigheid true = .geldig ∧
    Huurprijsbepaling.onredelijkVoordeel.geldt r = true := by cases r <;> cases b <;> decide

/-- Art. 7:265, slot: volgt uit de bepaling zelf dat partijen iets anders mogen afspreken? Art. 7:261 lid 1 zegt dat over het verhogen van het voorschot: "tenzij na het ingaan van de huur anders is overeengekomen". -/
@[artikel "7:265", artikel "7:261" 1]
def Huurprijsbepaling.andersAfTeSpreken (b : Huurprijsbepaling) (naIngaan : Bool) : Bool := b == .voorschotVerhogen && naIngaan

/-- Art. 7:265 met 7:247 en 7:247a: hoe dwingend deze bepaling van onderafdeling 2 is, "tenzij uit die bepalingen anders voortvloeit". `naIngaan`: de afspraak is na het ingaan van de huur gemaakt. In de vrije sector en bij een ligplaats geldt art. 7:265 naar de letter niet. -/
@[artikel "7:265"]
def Huurprijsregime.dwang (r : Huurprijsregime) (b : Huurprijsbepaling) (naIngaan : Bool := false) : Huurdwang := if Huurprijsbepaling.dwingendRecht.geldt r && !b.andersAfTeSpreken naIngaan then .dwingend else .regelend

/-- **"Huurder ziet af van de huurcommissie" is bij een gereguleerde woning nietig, en zelfs een gunstiger regeling kan niet.** In de vrije sector zegt de wet dat niet. -/
theorem art7_265_afzien (n i : Bool) : (Huurprijsregime.gereguleerd.dwang .aanvangstoets i).beding n = .nietig ∧ (Huurprijsregime.middelduur.dwang .aanvangstoets i).beding n = .nietig ∧ (Huurprijsregime.vrij.dwang .aanvangstoets i).beding n = .geldig ∧
    (Huurprijsregime.ligplaats.dwang .aanvangstoets i).beding n = .geldig := by cases n <;> cases i <;> decide

/-- **Tijdens de huur mag je wél een hoger voorschot voor energie afspreken, vooraf niet** (art. 7:265, slot, met 7:261 lid 1). Zo'n afspraak geldt vanaf de afgesproken dag. -/
theorem art7_265_voorschot (n : Bool) (d : Dag) : (Huurprijsregime.gereguleerd.dwang .voorschotVerhogen true).beding n = .geldig ∧ (Huurprijsregime.gereguleerd.dwang .voorschotVerhogen false).beding n = .nietig ∧ (Huurprijsregime.gereguleerd.dwang .voorschotVerlagen true).beding n = .nietig ∧
    (Voorschotgrond.afspraak d).vanaf = some d := by cases n <;> exact ⟨by decide, by decide, by decide, rfl⟩

/-- Ook hier is 699 van de 1000 te weinig, en wie al voor de kennisgeving naar de rechter ging, is op tijd. -/
theorem art7_261_grens (d : Dag) : ({ huurders := 1000, ingestemd := 699 } : Leveringswijziging).gebonden = false ∧ ({ huurders := 1000, ingestemd := 700 } : Leveringswijziging).gebonden = true ∧ ({ huurders := 10, ingestemd := 7, rechter := some (d, false) } : Leveringswijziging).gebonden = false :=
  ⟨by decide, by decide, rfl⟩

end Wetgeving.BurgerlijkWetboek
